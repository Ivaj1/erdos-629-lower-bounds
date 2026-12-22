import E629.Basic

/-! # Numerical bounds -/

namespace Erdos629

/-- Binomial coefficient in a form that the kernel evaluates quickly. -/
def ch (a b : ℕ) : ℕ := a.descFactorial b / b.factorial

theorem ch_eq (a b : ℕ) : a.choose b = ch a b := Nat.choose_eq_descFactorial_div_factorial a b

/-- For `q` colours and at most `N` vertices one of the two inequalities fails (the counting inequality is used with `r = q / 2`). -/
def bad (k N q : ℕ) : Prop :=
  k * N < q * ((q - 1 + (k - 1) - 1) / (k - 1)) ∨ N * (ch (q - k) (q / 2) + ch (q - k) (q - q / 2)) < 2 * ch q (q / 2)

instance (k N q : ℕ) : Decidable (bad k N q) := by unfold bad; infer_instance

theorem lower {k N Q : ℕ} (hk : 2 ≤ k) (hQ : k * (k - 1) * N < Q * (Q - 1))
    (h : ∀ q < Q, k ≤ q → bad k N q) : N + 1 ≤ n k := by
  apply le_n hk
  intro t q hq h2 h3
  by_contra hlt
  have ht : t ≤ N := by omega
  have hc : (q - 1) ⌈/⌉ (k - 1) = (q - 1 + (k - 1) - 1) / (k - 1) := Nat.ceilDiv_eq_add_pred_div _ _
  have hle : q - 1 ≤ (k - 1) * ((q - 1) ⌈/⌉ (k - 1)) := (ceilDiv_le_iff_le_mul (by omega)).1 le_rfl
  have h4 : k * t ≤ k * N := Nat.mul_le_mul_left _ ht
  have hqQ : q < Q := by
    by_contra hge
    have h5 : Q * (Q - 1) ≤ q * (q - 1) := Nat.mul_le_mul (by omega) (by omega)
    have h6 : q * (q - 1) ≤ (k - 1) * (q * ((q - 1) ⌈/⌉ (k - 1))) := by
      calc q * (q - 1) ≤ q * ((k - 1) * ((q - 1) ⌈/⌉ (k - 1))) := Nat.mul_le_mul_left _ hle
        _ = _ := by ring
    have h7 : (k - 1) * (q * ((q - 1) ⌈/⌉ (k - 1))) ≤ (k - 1) * (k * N) := Nat.mul_le_mul_left _ (h3.trans h4)
    have h8 : (k - 1) * (k * N) = k * (k - 1) * N := by ring
    omega
  rcases h q hqQ hq with hb | hb
  · rw [← hc] at hb; omega
  · have h9 := h2 (q / 2) (Nat.div_le_self _ _)
    rw [ch_eq, ch_eq, ch_eq] at h9
    have := Nat.mul_le_mul_right (ch (q - k) (q / 2) + ch (q - k) (q - q / 2)) ht
    omega

theorem n_two_ge : 6 ≤ n 2 := lower (N := 5) (Q := 4) (by norm_num) (by norm_num) (by decide +kernel)
theorem n_four_ge : 26 ≤ n 4 := lower (N := 25) (Q := 18) (by norm_num) (by norm_num) (by decide +kernel)
theorem n_five_ge : 48 ≤ n 5 := lower (N := 47) (Q := 32) (by norm_num) (by norm_num) (by decide +kernel)
theorem n_six_ge : 89 ≤ n 6 := lower (N := 88) (Q := 52) (by norm_num) (by norm_num) (by decide +kernel)
theorem n_seven_ge : 168 ≤ n 7 := lower (N := 167) (Q := 85) (by norm_num) (by norm_num) (by decide +kernel)
theorem n_eight_ge : 320 ≤ n 8 := lower (N := 319) (Q := 135) (by norm_num) (by norm_num) (by decide +kernel)
theorem n_nine_ge : 613 ≤ n 9 := lower (N := 612) (Q := 211) (by norm_num) (by norm_num) (by decide +kernel)
theorem n_ten_ge : 1181 ≤ n 10 := lower (N := 1180) (Q := 327) (by norm_num) (by norm_num) (by decide +kernel)

end Erdos629
