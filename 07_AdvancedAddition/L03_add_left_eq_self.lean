namespace MyNat

theorem add_left_eq_self (x y : ℕ) : x + y = y → x = 0 := by
  intro h
  nth_rewrite 2 [<-zero_add y] at h
  apply add_right_cancel at h
  exact h

end MyNat
