module

public import LoadingLog

set_option autoImplicit false
set_option warningAsError true

@[expose] public section

namespace GraphClustering

/-- Appendix R, Lean Lemma 24, Step 2. At x = V the logarithmic gain from
the odd terms is bounded by a quadratic. The linear term has mean zero. -/
theorem loading_odd_point {x r q m a b A B : ℝ}
    (hx : 0 ≤ x) (hx2 : x ≤ Real.sqrt 2) (hr : 0 ≤ r) (hr2 : r ≤ Real.sqrt 2)
    (hq : 0 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : 1 + b^2*x^2*q/2 ≤ A)
    (hB : B ≤ b*x*r + 21/100*b^3*x^3*m) (hB0 : 0 ≤ B) :
    Real.log (1 + a*B/A) - Real.log (1+a*b*r^2) ≤
      (a*b*b^2*max (21/100*m-r*q/2) 0*Real.sqrt 2/(1+a*b*r*Real.sqrt 2))*x^2 +
      (a*b*r/(1+a*b*r^2))*(x-r) -
      ((a*b)^2*r^2/(2*(1+a*b*r^2)*(1+a*b*r*Real.sqrt 2)))*(x-r)^2 := by
  let D := max (21/100*m-r*q/2) 0
  have hD : 0 ≤ D := le_max_right _ _
  have h1 : 1 ≤ A := le_trans (le_add_of_nonneg_right (by positivity)) hA
  have hA0 : 0 < A := zero_lt_one.trans_le h1
  have hratio : a * B / A - a*b*r*x ≤ a*b^3*x^3*D := by
    rw [sub_le_iff_le_add, div_le_iff₀ hA0]
    have hd : 21/100*m-r*q/2 ≤ D := le_max_left _ _
    linarith only [mul_le_mul_of_nonneg_left hB ha,
      mul_le_mul_of_nonneg_left hd (show 0 ≤ a*b^3*x^3 by positivity),
      mul_le_mul_of_nonneg_left h1 (show 0 ≤ a*b^3*x^3*D by positivity),
      mul_le_mul_of_nonneg_left hA (show 0 ≤ a*b*r*x by positivity)]
  have hfirst : Real.log (1 + a*B/A) - Real.log (1+a*b*r*x) ≤
      (a*b*b^2*D*Real.sqrt 2/(1+a*b*r*Real.sqrt 2))*x^2 := by
    have h := Real.log_le_sub_one_of_pos
      (show 0 < (1 + a*B/A) / (1 + a*b*r*x) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    apply h.trans
    calc
      _ = (a * B / A - a*b*r*x) / (1+a*b*r*x) := by
        rw [div_sub_one (by positivity)]
        congr 1
        ring
      _ ≤ (a*b^3*x^3*D) / (1+a*b*r*x) :=
        div_le_div_of_nonneg_right hratio (by positivity)
      _ = a*b^3*x^2*D * (x / (1+a*b*r*x)) := by ring
      _ ≤ a*b^3*x^2*D * (Real.sqrt 2 / (1+a*b*r*Real.sqrt 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [hx2]
      _ = _ := by ring
  have hupper : a*b*r*x ≤ a*b*r*Real.sqrt 2 :=
    mul_le_mul_of_nonneg_left hx2 (by positivity)
  have hmean : a*b*r^2 ≤ a*b*r*Real.sqrt 2 := by
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hsecond := loading_log_gap (by positivity) (by positivity) hupper hmean
  dsimp [D] at hfirst
  convert add_le_add hfirst hsecond using 1 <;> ring

end GraphClustering
