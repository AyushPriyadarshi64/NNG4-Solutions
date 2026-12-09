namespace MyNat

theorem le_antisymm (x y : ℕ) (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  cases hxy with a ha
  cases hyx with b hb
  rw[ha] at hb
  rw[add_assoc] at hb
  nth_rewrite 1 [← add_zero x] at hb
  apply add_left_cancel at hb
  symm at hb
  apply add_right_eq_zero at hb
  rw[hb] at ha
  rw[add_zero] at ha
  symm at ha
  exact ha

end MyNat
