import subprocess,sys,json,threading,os
from pathlib import Path
root=Path.cwd()
env=os.environ.copy()
env['LEAN_PATH']=str(root/'verification/source-faithful-restart/workers/volume-comparison')+':'+str(root/'verification/source-faithful-restart/workers/shifts-she')+':'+str(root/'verification/source-faithful-restart/workers/hull-quotient')+':'+str(root/'verification/source-faithful-restart/workers/descent-ipl')+':'+str(root/'verification/source-faithful-restart')
env['LEAN_NUM_THREADS']='1'
env['XDG_CACHE_HOME']=str(root/'.cache-home')
server=subprocess.Popen(['lake','env','lean','--server'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=open(str(root/'verification/source-faithful-restart/workers/descent-ipl/ActualOriginalAllLogDiagramVerticesLsp.stderr'),'w'),env=env)
lock=threading.Lock()
initialized=threading.Event()
versions={}
def send(data):
    payload=json.dumps({'jsonrpc':'2.0',**data}).encode()
    with lock:
        server.stdin.write(b'Content-Length: '+str(len(payload)).encode()+b'\r\n\r\n'+payload)
        server.stdin.flush()
def reader():
    while True:
        headers={}
        while True:
            line=server.stdout.readline()
            if not line:return
            if line in (b'\r\n',b'\n'):break
            key,value=line.decode().split(':',1)
            headers[key.lower()]=value.strip()
        message=json.loads(server.stdout.read(int(headers['content-length'])))
        if message.get('id')==1 and 'result' in message:
            initialized.set()
            continue
        method=message.get('method','')
        if method=='textDocument/publishDiagnostics':
            params=message['params']
            out={'file':params.get('uri'),'version':params.get('version'),'diagnostics':[{'line':d['range']['start']['line']+1,'severity':d.get('severity'),'message':d['message']} for d in params['diagnostics']]}
            Path(root/'verification/source-faithful-restart/workers/descent-ipl/ActualOriginalAllLogDiagramVerticesLsp-diagnostics.json').write_text(json.dumps(out))
            if any(d.get('severity')==1 for d in out['diagnostics']):print(json.dumps(out),flush=True)
        elif method=='$/lean/fileProgress':
            params=message['params']
            if not params.get('processing'):
                print(json.dumps({'done':params.get('textDocument',params.get('uri'))}),flush=True)
        elif 'id' in message and 'method' in message:
            send({'id':message['id'],'result':None})
        elif 'error' in message:
            print(json.dumps(message),flush=True)
threading.Thread(target=reader,daemon=True).start()
send({'id':1,'method':'initialize','params':{'processId':os.getpid(),'rootUri':root.as_uri(),'capabilities':{}}})
if not initialized.wait(30):raise SystemExit('Initialization timed out')
send({'method':'initialized','params':{}})
print('Lean language server ready. Use open/check/quit JSON commands.',flush=True)
try:
    for line in sys.stdin:
        command=json.loads(line)
        if 'quit' in command:break
        if 'close' in command:
            closed_uri=Path(command['close']).resolve().as_uri()
            send({'method':'textDocument/didClose','params':{'textDocument':{'uri':closed_uri}}})
            versions.pop(closed_uri,None)
            continue
        key='open' if 'open' in command else 'check'
        path=Path(command[key]).resolve()
        uri=path.as_uri()
        text=path.read_text()
        if uri not in versions:
            versions[uri]=1
            send({'method':'textDocument/didOpen','params':{'textDocument':{'uri':uri,'languageId':'lean4','version':1,'text':text}}})
        else:
            versions[uri]+=1
            send({'method':'textDocument/didChange','params':{'textDocument':{'uri':uri,'version':versions[uri]},'contentChanges':[{'text':text}]}})
        print(json.dumps({'submitted':str(path),'version':versions[uri]}),flush=True)
finally:
    server.terminate()
    try:server.wait(timeout=10)
    except subprocess.TimeoutExpired:server.kill()
