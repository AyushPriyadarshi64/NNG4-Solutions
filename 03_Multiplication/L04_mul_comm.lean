namespace MyNat

theorem mul_comm (a b : ℕ) : a * b = b * a := by
  induction b with d hd
  rw[mul_zero,zero_mul]
  rfl
  rw[mul_succ,succ_mul]
  rw[hd]
  rfl

end MyNat
