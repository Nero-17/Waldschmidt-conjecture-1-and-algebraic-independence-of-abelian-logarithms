import U29NormalSignedAssignedPrice
import U29AssignedPolynomialRelabel
import Q484.Spectral.LaurentNodes

namespace Q484.Unnumbered20
open Q484.ExtensionsFull Q484.HeightGrid Q484.Criterion Q484.Tensor Q484.Spectral Q484.Upper
open Real Polynomial
open scoped Classical
set_option maxHeartbeats 5500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

private theorem u29PriceShift (f : GaussianInt →+* ℂ) (S b : ℕ) (z : ℂ) (hz : z ≠ 0)
    (q : GaussianInt[X]) :
    gaussianEval f (S+b) z q * z^S = gaussianEval f b z q := by
  simp only [gaussianEval, zpow_neg, zpow_natCast, pow_add]
  field_simp <;> ring

theorem u29_laurent_node_price {I H : Type} [Fintype I] [DecidableEq I]
    [Fintype H] [DecidableEq H] {A s d U : ℕ} (t : ℕ)
    (packed : PackedWidths A (Fintype.card I) (Fintype.card H) s d U)
    (hs : 0 < s) (hu : 40 ≤ (U:ℝ)) (hsU : (s:ℝ) ≤ U)
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    {f : ProbeImage} (hf : targetImages targets f)
    (G : OrdinarySystem (ChainSites s)) (a : ℝ)
    (normal : ProbeNormal f.cost (chainPosition s U) G a) (ha : 0 < a) :
    let width := ⌊(A:ℝ)*Fintype.card I*Fintype.card H*((U:ℝ)^500)⁻¹⌋₊
    ∃ (r : ℕ) (c h : ℝ), 0 < r ∧ c ≤ (U:ℝ) ∧ 0 ≤ c ∧ 0 ≤ h ∧
      c + h ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (s:ℝ) - 2*h ∧
      (Fintype.card (Fin r × I) : ℝ) ≤ exp (c * log 2) ∧
      (Fintype.card (Fin (packingBound A r s) × H) : ℝ) ≤ exp (h * log 2) ∧
      (width : ℝ) ≤ (Fintype.card (Fin r × I) : ℝ) *
        Fintype.card (Fin (packingBound A r s) × H) * ((U:ℝ)^500)⁻¹ ∧
      let base := (t:ℝ) * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val
      ∀ (ρ : ℕ), ρ ≤ width →
      ∀ (blocks : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
        (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
        (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
        (q : GaussianInt[X])
        (L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
        (R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
        (b : ℕ),
        let N := t*(b+s*(b+b)+b)+b
        let M := u29M blocks P Q
        let left := L.submatrix id (u29Swap I H A)
        let right := R.submatrix (u29Swap I H A) id
        ∀ (w : Fin (2*N+1) → ℂ) (i : Fin (2*N+1)) (sign : Bool),
          let z := laurentNodes N i
          let emb := if sign then gaussianPlus else gaussianMinus
          G.value (siteBasis s d t)
            ((w i / 2) • (gaussianEval emb b z q •
              chainOutput (t := t) (fun bits j => (M bits j).map (gaussianEval emb (2*b) z))
                (right.map (gaussianEval emb b z)) (left.map (gaussianEval emb b z)))) ≤
            exp (base * log 2 / a) := by
  intro width
  obtain ⟨r,c,h,hr,hc,hc₀,hh₀,vol,gap,card,aux,rank,price⟩ :=
    u29_normal_signed_assigned_price (I := I) (H := H) t packed hs hu hsU
      ord ext terminal hf G a normal ha
  refine ⟨r,c,h,hr,hc,hc₀,hh₀,vol,gap,card,aux,rank,?_⟩
  intro base ρ hρ blocks P Q q L R b N M left right w i sign z emb
  have hz : z ≠ 0 := laurentNodes_ne_zero N i
  have bound := price ρ hρ blocks P Q q L R N z hz sign (w i / 2)
  have rel : assignedChain (t := t) blocks P Q q L R = weightedChain q M left right :=
    funext (u29AssignedPolynomialRelabel blocks P Q q L R)
  rw [rel, weightedChain_eval q M left right N b (b+b) b z hz sign] at bound
  have cancel (g : GaussianInt →+* ℂ) :
      gaussianEval g N z q * z ^ (t*(b+s*(b+b)+b)) = gaussianEval g b z q :=
    u29PriceShift g _ b z hz q
  simp only [cancel] at bound
  rw [two_mul b]
  exact bound

#print axioms u29_laurent_node_price
end Q484.Unnumbered20
