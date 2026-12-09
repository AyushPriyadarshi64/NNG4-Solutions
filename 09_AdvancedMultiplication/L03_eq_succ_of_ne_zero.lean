namespace MyNat

theorem eq_succ_of_ne_zero (a : ℕ) (ha : a ≠ 0) : ∃ n, a = succ n := by
  cases a with d
  tauto
  contrapose! ha
  tauto

end MyNat
