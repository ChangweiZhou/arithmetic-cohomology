#!/usr/bin/env python3
"""Limit compiler concurrency; forward arguments unchanged to the genuine Lean binary."""
import fcntl,os,sys,time,json,hashlib
from pathlib import Path
runtime=Path('/private/tmp/parshin-sparkie-merge-prep/compile-runtime')
real=Path('/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean')
args=sys.argv[1:]
diagnostic=args in (['--version'],['--githash'],['--print-prefix'])
held=None
if not diagnostic:
 while held is None:
  for i in range(2):
   stream=(runtime/'locks'/('slot'+str(i))).open('a')
   try:fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB)
   except BlockingIOError:stream.close();continue
   held=stream;os.set_inheritable(stream.fileno(),True);break
  if held is None:time.sleep(0.25)
record={'pid':os.getpid(),'cwd':os.getcwd(),'arguments':args,'real_lean':str(real),'diagnostic':diagnostic,'slot_reserved':held is not None}
(runtime/'invocations'/(str(time.time_ns())+'.json')).write_text(json.dumps(record)+'\n')
os.environ['LEAN_NUM_THREADS']='1'
os.execv(str(real),[str(real),*args])
