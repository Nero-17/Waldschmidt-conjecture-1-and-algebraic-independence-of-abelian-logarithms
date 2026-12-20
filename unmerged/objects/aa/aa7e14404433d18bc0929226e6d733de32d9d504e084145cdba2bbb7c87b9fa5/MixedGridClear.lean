import Q484.MixedFull.MixedGridWordEnvelope
import Q484.Local.EnvelopeIdeal
import Q484.HeightGrid.NodesCost

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
namespace Q484.Mixed
open Q484.Readout Q484.Geometry Q484.Local Q484.PositiveSection Q484.ReceivingFull
open Q484.Smooth Q484.Division Q484.Spread MvPolynomial
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

open Q484.HeightGrid
theorem clearJointGrid {F V : Type} [Field F] [NumberField F] {H : ℝ}
    {family : F → Prop} (h : jointEnvelope family H) :
    ∃ a : ℕ, a ≠ 0 ∧ Real.log (a:ℝ) ≤ H * (Module.finrank ℚ F : ℝ) ∧
      ∀ p : MvPolynomial V F, (∀ i, family (p.coeff i)) → clearsGrid a p := by
  obtain ⟨D,hn,hlog,hclear⟩ := h.ideal
  refine ⟨D.absNorm, mt Ideal.absNorm_eq_zero_iff.mp hn, ?_, ?_⟩
  · exact (div_le_iff₀ (show (0:ℝ) < Module.finrank ℚ F by
      exact_mod_cast Module.finrank_pos)).mp hlog
  intro p hp
  have hc (i : V →₀ ℕ) : (MvPolynomial.C (D.absNorm:F) * p).coeff i ∈
      (algebraMap (𝓞 F) F).range := by
    rw [coeff_C_mul]
    obtain ⟨z,hz⟩ := hclear _ (hp i) _ (Ideal.absNorm_mem D)
    exact ⟨z, by simpa only [map_natCast] using hz.symm⟩
  choose b hb using hc
  refine ⟨∑ i ∈ (MvPolynomial.C (D.absNorm:F) * p).support, monomial i (b i), ?_⟩
  rw [map_sum]
  conv_lhs => rw [MvPolynomial.as_sum (MvPolynomial.C (D.absNorm:F) * p)]
  exact Finset.sum_congr rfl fun i _ => by rw [map_monomial, hb]

variable {n dim l N : ℕ} [NeZero N] {T U : Type}
    (e : Fin dim ≃ Fin n ⊕ T) (h : Fin l ≃ Unit ⊕ (Option (Fin dim) × Fin dim))
    {K F : Type} [Field K] [Field F] [Algebra K F] [NumberField F]
    {V : AbelianVariety K} {E : VectorExtension V} {ρ : Type} [Fintype ρ]
    {base : fieldSource K ⟶ E.total}
    (C : RegularChart E.total base ρ)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (label : (Fin n ⊕ T → ZMod N) →+ vectorPoints E T F)
    (A J : ℕ)
    (q : U → MvPolynomial (Unit ⊕ (Option (Fin dim) × ρ)) F)

local notation "Σ₀" => Unit ⊕ (Option (Fin dim) × ρ)
local notation "Y₀" => FullGrid (Fin n ⊕ T) N

def mixedGridTuple (y : Y₀) : (Σ₀) → F :=
  let Y := fun i : Option (Fin dim) => (gridBlock 0 label y (i.map e)).1
  if hy : mixedKeep C Y then mixedTuple C ((y.1.val : F) / N) Y hy else 0

theorem mixedGridPolynomial_clearsGrid :
    letI := (sectionConstants C).toAlgebra
    ∀ (D : Fin n → Derivation K Γ(E.total.left,C.U) Γ(E.total.left,C.U))
      (P : Fin n → ρ → MvPolynomial ρ K),
    (∀ a j, aeval C.coord (P a j) = D a (C.coord j)) →
    let W := fun a u => MvPolynomial.map (algebraMap K F) (mixedOtherW e h P a u)
    ∀ (d b : ℕ) (H G B : ℝ),
    (∀ u, (q u).totalDegree ≤ d) →
    (∀ t j, (W t j).totalDegree ≤ b) →
    jointEnvelope (K := F) (fun z => ∃ u a, (q u).coeff a = z) H →
    jointEnvelope (K := F) (fun z => ∃ t j a, (W t j).coeff a = z) G →
    jointEnvelope (K := F) (fun z => ∃ y i, mixedGridTuple e C label y i = z) B →
    ∃ a : ℕ, a ≠ 0 ∧ Real.log (a:ℝ) ≤
      (2 * mixedGridWordCost ρ dim l A J d b H G B) * (Module.finrank ℚ F : ℝ) ∧
      ∀ u y (j : Fin l → ℕ), (∑ i, j i) ≤ J →
        clearsGrid a (mixedGridPolynomial e h C (fun i => D i) label y A J (q u) j) := by
  let _ := (sectionConstants C).toAlgebra
  intro D P hp W d b H G B hd he hc hw hx
  obtain ⟨a,hn,hl,hc'⟩ := clearJointGrid (V := Fin n ⊕ T)
    (mixedGridWordEnvelope e h C label A J q D P hp d b H G B hd he hc hw hx)
  exact ⟨a,hn,hl,fun u y j hj => hc' _ (fun i => ⟨u,y,j,hj,i,rfl⟩)⟩

#print axioms mixedGridPolynomial_clearsGrid
end
end Q484.Mixed

