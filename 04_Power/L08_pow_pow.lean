namespace MyNat

theorem pow_pow (a m n : ℕ) : (a ^ m) ^ n = a ^ (m * n) := by
  induction m with d hd
  rw[pow_zero,one_pow,zero_mul,pow_zero]
  rfl
  rw[pow_succ,succ_mul,mul_pow,pow_add]
  rw[hd]
  rfl

end MyNat
