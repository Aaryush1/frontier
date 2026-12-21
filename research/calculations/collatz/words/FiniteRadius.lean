import MarksRadius

/-! # Prefix length needed to cover the compared offsets and their parity blocks -/

namespace CollatzAlphabet

def cutoff (C m D : ℕ) : ℕ := 2*marksRadius (C+5) m D + 4

end CollatzAlphabet
