# From a fixed 45-digit suffix, extend one digit at a time.
b=674
s=pow(b,40,10**45)
assert len(str(s))==45 and '0' not in str(s)
print(s)
for k in range(45,145):
    step=2**(k-42)*5**(k-1)
    options={(pow(b+i*step,40,10**(k+1))-s)//10**k:b+i*step for i in range(10)}
    assert set(options)==set(range(10))
    d=1+k%9
    b=options[d]
    s+=d*10**k
    assert pow(b,40,10**(k+1))==s
print(b,s)
