namespace MyNat

theorem succ_le_succ (x y : ℕ) (hx : succ x ≤ succ y) : x ≤ y := by
  cases hx with c hc
  use c
  rw[succ_add] at hc
  apply succ_inj at hc
  exact hc

end MyNat
