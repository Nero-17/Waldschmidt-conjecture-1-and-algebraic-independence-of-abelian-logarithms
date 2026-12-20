import Q484.HeightFull.ChosenStageLetterArch
import Q484.SingleCrystal.StreamWideBudget
namespace Q484.SingleCrystal
open Q484.Scales Q484.HeightGrid Filter
set_option maxHeartbeats 2600000
theorem unifiedGuardActualBudget {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ}
    (hk : 0 < k) (L : ℕ) (a C r δ power : ℝ) (ha : 0 < a) (hc : 0 ≤ C)
    (hr : C+5 ≤ r) (hp : r+1 ≤ power) (hd : δ ≤ power) :
    ∀ᶠ i in atTop,
    let P := precision a (m i) (D i)
    let R := smoothR (m i)
    let cap := P*R^C
    let U := auxU k (m i)
    let p := k*(3*2^k)
    let tol := (2:ℝ)^(-3*P*R^power)
    ∀ (V : Type) [Fintype V] (Y D₀ T fixed s t₀ J₀ registers : ℕ) (B C₀ c u : ℝ),
    0 ≤ u → c+u+u+2 ≤ C → 0 ≤ B →
    let degree := max D₀ (T*fixed)
    let Z := 1 + (s:ℝ)*t₀*max 1 (C₀*((degree+1:ℕ):ℝ)^fixed)*(1+J₀:ℝ)^registers
    let mass₀ := (Y:ℝ) * (gridMassFactor V degree * max (B * ((degree+1:ℕ):ℝ)^D₀) (Z ^ T))
    Real.logb 2 (max 1 (Y:ℝ)) ≤ P*R^c →
    (degree:ℝ)+2 ≤ P*R^c → (T:ℝ) ≤ P*R^c →
    Real.logb 2 (max 1 B) ≤ P*R^c →
    1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t₀:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((degree:ℝ)+1)*fixed) +
      Real.logb 2 (1+(J₀:ℝ))*registers ≤ R^u →
    Real.logb 2 ((degree:ℝ)+1) ≤ R^u → (Fintype.card V:ℝ) ≤ R^u →
    ∀ {dim size bits bits₀ : ℕ} {B₁ b₁ : ℝ},
      dim ≤ 2^(U/2) → size ≤ (m i)^L → bits ≤ U → (bits₀:ℝ) ≤ (m i:ℝ)*R^r →
      
      B₁ ≤ (2:ℝ)^cap → b₁ ≤ (2:ℝ)^cap →
      ∃ t : ℕ, 3 ≤ t ∧ bits₀ ≤ t ∧ (t:ℝ) ≤ P*R^r ∧
        (1+(dim:ℝ)*(max 1 mass₀)^k)^p * (max 1 (size:ℝ))^(p*(k*degree)) ≤ 2^t ∧
        B₁ ≤ 2^t ∧ b₁ + (tol+tol) ≤ 2^t ∧
        tol+tol ≤ (2:ℝ)^(-(P/2*R^δ) -
          (((t:ℝ)+((t*4:ℕ):ℝ))*((bits:ℝ)+1)+bits+t+2+(p:ℝ)+((t:ℝ)+t)*(p:ℝ))) := by
  filter_upwards [streamWideBudget h hk L a C r δ power ha hc hr hp hd,
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 2)] with i wide hR
  intro P R cap U p tol V _ Y D₀ T fixed s t₀ J₀ registers B C₀ c u hu hcA hB
  intro degree Z mass₀ hY hdeg hT hBlog hRight hlog hV dim size bits bits₀ B₁ b₁ hdim hsize hbits hbits₀ hbj hb
  obtain ⟨hdg,hm⟩ := chosenStageLetterArch V Y D₀ T fixed s t₀ J₀ registers B C₀ R c u C P
    (by unfold P precision; positivity) hR hu hcA hB hY hdeg hT hBlog hRight hlog hV
  obtain ⟨t,ht,hle,htop,hop,_,h₁,h₂,hgap⟩ :=
    wide hdim hsize hbits hbits₀ hm hdg hbj hbj hb
  exact ⟨t,ht,hle,htop,hop,h₁,h₂,hgap⟩
#print axioms unifiedGuardActualBudget
end Q484.SingleCrystal
