namespace MyNat

theorem le_succ_self (x : ℕ) : x ≤ succ x := by
  use 1
  rw[one_eq_succ_zero]
  rw[add_succ,add_zero]
  rfl

end MyNat
