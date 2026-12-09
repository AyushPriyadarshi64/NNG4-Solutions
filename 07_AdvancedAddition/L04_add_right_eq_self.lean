namespace MyNat

theorem add_right_eq_self (x y : ℕ) : x + y = x → y = 0 := by
  intro h
  nth_rewrite 2 [<-add_zero x] at h
  apply add_left_cancel at h
  exact h

end MyNat
