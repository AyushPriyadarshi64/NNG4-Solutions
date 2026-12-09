namespace MyNat

example (a b c : ℕ) : a + (b + 0) + (c + 0) = a + b + c := by
  repeat rw[add_zero]
  rfl

end MyNat
