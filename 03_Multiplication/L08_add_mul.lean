namespace MyNat

theorem add_mul (a b c : ℕ) : (a + b) * c = a * c + b * c := by
  nth_rewrite 1 [mul_comm]
  nth_rewrite 2 [mul_comm]
  nth_rewrite 3 [mul_comm]
  rw[mul_add]
  rfl

end MyNat
