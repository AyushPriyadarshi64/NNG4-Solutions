namespace MyNat

theorem le_mul_right (a b : ℕ) (h : a * b ≠ 0) : a ≤ a * b := by
  apply mul_left_ne_zero at h
  cases b with d hd
  tauto
  use (a*d)
  rw[mul_succ,add_comm]
  rfl

end MyNat
