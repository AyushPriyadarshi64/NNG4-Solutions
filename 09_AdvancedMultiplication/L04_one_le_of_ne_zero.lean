namespace MyNat

theorem one_le_of_ne_zero (a : ℕ) (ha : a ≠ 0) : 1 ≤ a := by
  apply eq_succ_of_ne_zero at ha
  cases ha with n hn
  rw[hn]
  rw[one_eq_succ_zero]
  use n
  rw[succ_add,zero_add]
  rfl

end MyNat
