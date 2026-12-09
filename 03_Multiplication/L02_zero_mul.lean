namespace MyNat

theorem zero_mul (m : ℕ) : 0 * m = 0 := by
  induction m with d hd
  rw[mul_zero]
  rfl
  rw[mul_succ]
  rw[hd]
  rw[add_zero]
  rfl

end MyNat
