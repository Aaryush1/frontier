from dualrefine import *
def certify():
 # The coarse sweep found one conflict-limited instance in each of these two windows.
 focus=V[:48]+V[576:]
 revisit([(1,v)for v in focus],cap=32000,secs=31)
if __name__=='__main__':certify()
