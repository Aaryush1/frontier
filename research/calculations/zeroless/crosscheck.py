# Direct independent check on the first million natural numbers.
bases = [b for b in range(2, 1000001, 2) if b % 5]
print(len(bases), sum(b == 2 or '0' not in str(b**40)[-16:] for b in bases),
      [b for b in bases if '0' not in str(b**40)])
