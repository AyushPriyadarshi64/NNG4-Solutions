namespace MyNat

theorem mul_ne_zero (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  contrapose! ha
  cases b with c hc
  tauto
  rw[mul_succ] at ha
  apply add_left_eq_zero at ha
  exact ha

end MyNat
