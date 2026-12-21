import Alphabet

/-! # Radius for finding simultaneous parsed high states -/

namespace CollatzAlphabet

def marksRadius (C m D : ℕ) : ℕ :=
  (4*C+1) * (4*C + m*(4*C+D) + 1)

end CollatzAlphabet
