namespace MyNat

theorem succ_add (a b : ℕ) : succ a + b = succ (a + b) := by
  induction b with d hd
  rw[add_zero,add_zero]
  rfl
  rw[add_succ]
  rw[hd]
  rw[add_succ]
  rfl

end MyNat
