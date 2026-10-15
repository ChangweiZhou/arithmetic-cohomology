# Transcription of the pinned repository's genus3_gluing_formula.py.
def gluing_coefficients(alpha,beta,a,b):
 A,B=alpha,beta
 return {
 (4,0,0):A*A*B*B-A*A*B-A*B*B+A*B,
 (2,2,0):a*A*A*B-a*A*B*B-a*A*B+a*B*B+b*A*A-2*b*A*B+b*B*B+A*A*B-2*A*B**3+2*A*B*B-2*A*B+B**3,
 (2,1,1):-2*a*A*A*B*B+4*a*A*B*B-2*a*B*B-2*b*A*A*B+2*b*A*B*B+2*b*A*B-2*b*B*B-2*A*A*B*B+2*A*B**3+2*A*B*B-2*B**3,
 (2,0,2):a*A*A*B*B-a*A*B**3-a*A*B*B+a*B**3+b*A*A*B-2*b*A*B**3+2*b*A*B*B-2*b*A*B+b*B**3+A*A*B*B-2*A*B**3+B**4,
 (0,4,0):-a*A*B*B+a*A*B+a*B**3-a*B*B-A*B*B+A*B+B**4-B**3,
 (0,3,1):2*a*A*B**3-2*a*A*B*B-2*a*B**3+2*a*B*B-2*b*A*B*B+2*b*A*B+2*b*B**3-2*b*B*B+2*A*B**3-2*A*B*B-2*B**4+2*B**3,
 (0,2,2):a*a*A*B**3-a*a*A*B*B-a*a*B**3+a*a*B*B+a*b*A*B*B-a*b*A*B-a*b*B**3+a*b*B*B+a*A*B**3-a*A*B*B-a*B**4+a*B**3+4*b*A*B**3-2*b*A*B*B-2*b*A*B-2*b*B**4-2*b*B**3+4*b*B*B,
 (0,1,3):2*a*b*A*B**3-2*a*b*A*B*B-2*a*b*B**3+2*a*b*B*B+2*b*b*A*B*B-2*b*b*A*B-2*b*b*B**3+2*b*b*B*B-2*b*A*B**3+2*b*A*B*B+2*b*B**4-2*b*B**3,
 (0,0,4):-a*b*A*B**3+a*b*A*B*B+a*b*B**4-a*b*B**3-b*b*A*B*B+b*b*A*B+b*b*B**4-b*b*B**3}
def reconstruction_scalar(A,B,a,b):
 return B*(B-1)*(B-A)*(a*a*A*A*B*B-2*a*a*A*B*B+a*a*B*B+2*a*b*A*A*B-2*a*b*A*B*B-2*a*b*A*B+2*a*b*B*B+2*a*A*A*B*B-2*a*A*B**3-2*a*A*B*B+2*a*B**3+b*b*A*A-2*b*b*A*B+b*b*B*B+2*b*A*A*B-4*b*A*B**3+4*b*A*B*B-4*b*A*B+2*b*B**3+A*A*B*B-2*A*B**3+B**4)
