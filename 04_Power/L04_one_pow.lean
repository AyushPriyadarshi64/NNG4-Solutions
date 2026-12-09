namespace MyNat

theorem one_pow (m : ℕ) : (1 : ℕ) ^ m = 1 := by
  induction m with d hd
  rw[pow_zero]
  rfl
  rw[pow_succ]
  rw[hd]
  rw[mul_one]
  rfl

end MyNat
