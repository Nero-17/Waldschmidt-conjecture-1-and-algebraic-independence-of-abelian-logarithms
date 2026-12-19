import Q484.SignedFull.FamilyBase
import Q484.Signed.SigmaBernardiResult

namespace Q484.Signed
open Q484.Height Q484.HeightGrid Q484.Mixed Q484.Crystal

local instance familyBasePrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/- The logarithms here already descend to ℚₚ. Only their algebraic
scales and the finite family of algebraic coordinates enter the number field. -/
set_option maxHeartbeats 5000000 in
theorem cm_family_base_actual {I : Type} {ι : I → Type} [LinearOrder (Σ i, ι i)]
    [Finite (Σ i, ι i)] [Finite (PairIndex (Σ i, ι i))]
    (W : I → WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (K : Type) [NontriviallyNormedField K] [NormedAlgebra ℚ_[p.val] K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K] [DecidableEq K] [IsAlgClosed K]
    (F : Subfield K) [IsAlgClosed F] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F K]
    (E' : WeierstrassCurve K) [E'.IsElliptic]
    [∀ i q, TopologicalSpace (bernardiFibre (W i) q)]
    (D : ∀ i, SigmaBernardiData (W i) p K F E')
    (g : Kˣ →* Multiplicative K) (hg : NormalizedLog p.val (RingHom.id K) g)
    (h1 : E'.a₁ = 0) (h3 : E'.a₃ = 0) (h2 : E'.a₂ ∈ F) (h4 : E'.a₄ ∈ F) (h6 : E'.a₆ ∈ F)
    (R : ∀ i, SigmaBernardiResult (D i) g h1 h3)
    (v : ∀ i, ι i → ((W i).map (Int.castRingHom ℚ)).Point)
    (m : ℕ) (d : ∀ i, ((W i).map (Int.castRingHom ℚ)).Point → F)
    (S : (Σ i, ι i) → Fˣ) (A y : PairIndex (Σ i, ι i) → Fˣ)
    (extra : Set F) (hextra : extra.Finite) :
    let Q := fun a : Σ i, ι i => (m : K) * (((R a.1).l : K) * (R a.1).q (v a.1 a.2))
    let chart := (sigma_formal_chart_exists E' h1 h3).choose
    let x := cmReceivingFrame g (bernardiSum chart) Q (cmZeta E' chart ∘ Q)
      (fun a => ((S a : F) : K)) (fun a => (d a.1 (v a.1 a.2) : K))
      (fun j => ((A j : F) : K)) (E'.a₂ / 3)
    ∃ B : IntermediateField ℚ K, ∃ _ : NumberField B, B.toSubfield ≤ F ∧
      E'.a₁ ∈ B ∧ E'.a₂ ∈ B ∧ E'.a₃ ∈ B ∧ E'.a₄ ∈ B ∧ E'.a₆ ∈ B ∧
      (∀ a : Σ i, ι i, ((R a.1).l : K) ∈ B) ∧ (∀ i, ((S i : F) : K) ∈ B) ∧
      (∀ a : Σ i, ι i, (d a.1 (v a.1 a.2) : K) ∈ B) ∧ (∀ e, ((A e : F) : K) ∈ B) ∧
      (∀ e, ((y e : F) : K) ∈ B) ∧ (∀ z ∈ extra, (z : K) ∈ B) ∧
      (∀ i, x i ∈ cmBaseClosure p.val B.val) ∧ CMFamilyEmbeddings p.val B.val x := by
  intro Q chart x
  let q := fun a : Σ i, ι i => (R a.1).L (bernardiActualPoint (W a.1) p.val (v a.1 a.2))
  let Y := fun e => (y e : F)
  obtain ⟨B,hB,inc,b1,b2,b3,b4,b6,bl,bs,bd,ba,be,bx,emb⟩ :=
    cm_family_base p.val F g hg (Classical.choice (sigma_formal_chart_exists E' h1 h3).choose_spec)
      h1 h3 h2 h4 h6 m q (fun a => (R a.1).l) (fun a => (S a : F))
      (fun a => d a.1 (v a.1 a.2)) (fun e => (A e : F)) (Set.range Y ∪ extra)
      ((Set.finite_range Y).union hextra)
  exact ⟨B,hB,inc,b1,b2,b3,b4,b6,bl,bs,bd,ba,fun e => be _ (Or.inl ⟨e,rfl⟩),
    fun z hz => be z (Or.inr hz),bx,emb⟩

end Q484.Signed
