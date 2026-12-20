import Q484.JointCrystal.ManyNodeAwayDecodedRatio
import Q484.JointCrystal.ManyNodeAwayShortPair
import Q484.JointCrystal.ManyNodeAwayCurve
import Q484.CrystalFull.JetTorAway
namespace Q484.JointCrystal
open Q484.Height Q484.Crystal Q484.HeightFull Finset Q484.Height.MarkedUnit NumberField
open Q484.Local Q484.Height.MarkedProjection Real WeierstrassCurve.Affine Q484.AddChange
open scoped Classical
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

theorem manyNodeAwayPhysical {I K : Type} [Field K] [NumberField K] [LinearOrder I] [Fintype I]
    {J : I → Type} [∀ i, Fintype (J i)] [∀ i, Fintype (Labels J i)]
    (a₂ a₃ g₂ g₃ : K) (u w : ∀ i, Labels J i → K) :
    ∃ M' M₀ M₁ : ℕ, ∃ P₁ : ℝ, 0 < M' ∧ 0 < M₀ ∧ 0 < M₁ ∧ 0 ≤ P₁ ∧
    ∀ {F A₀ A₁ E : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup E]
    [((markedShort a₂ a₃).baseChange F).IsElliptic]
    [((markedShort g₂ g₃).baseChange F).IsElliptic]
    {d N : ℕ} [NeZero N] (idx : Fin d ≃ Col I (PairIndex I))
    (P₀ Q : E) (hQ : N • Q = P₀) (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : E →+ (I → A₁))
    (row : ∀ z, (basis z).1 = coordinateKilledBy N I β (torsionProjection N base z))
    (mark : ∀ i, J i → A₁) (aux : ∀ i, J i → Fin 3 → A₁)

    (φ₀ : A₀ →+ Point ((markedShort a₂ a₃).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj : Function.Injective φ₁)
    (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u (.inl i) j))
    (hw : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (w (.inl i) j))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    {T : ∀ i, J i → Type} [∀ i k, AddCommGroup (T i k)]
    (pr : ∀ i k, T i k →+ A₁) (κ : ∀ i k, (pr i k).ker ≃+ Additive Fˣ)
    (sec : ∀ i k, A₁ → T i k) (hsec : ∀ i k a, pr i k (sec i k a) = a)
    (lift : ∀ i k, E →+ T i k)
    (recv : Finset (FinitePlace F)) (M : ℕ), 0 < M → M' ∣ M →
    ∀ (b δ : FinitePlace F → ℝ) (B D : ℝ), (∀ v, 0 ≤ b v) → (∀ v, 0 ≤ δ v) →
    (∀ s, coefficientCost s b (fun _ => 0) ≤ B) → (∀ s, coefficientCost s δ (fun _ => 0) ≤ D) →
    let R := fun v : FinitePlace F => exp (2*log ((v ((M*N:ℕ):F))⁻¹))
    let X := fun a => markedX (φ₁ a)
    let X₀ := fun a => markedX (φ₀ a)
    let tor := hpMarkedTor pr κ sec hsec (fun i k => lift i k)
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let r := y (idx.symm .scalar)
      let dec := curveModelDecode N P₀ Q hQ basis β₀ β (y ∘ idx.symm)
      let z := curveModelMarked N P₀ dec.1
      let a := fun j => (dec.2.1 j).val
      let t := fun j => (dec.2.2 j).val
      N • z = r.val • P₀ → (∀ j, N • a j = 0) → (∀ j, N • t j = 0) →
      (∀ i, base z i ≠ 0 ∧ v (X (base z i)) ≤ R v) →
      (∀ i j, ∀ w ∈ slopeWindow (mark i j) (aux i j), base z i + w ≠ 0 ∧ v (X (base z i + w)) ≤ R v) →
      (∀ j, t j ≠ 0 ∧ v (X (t j)) ≤ R v) → (∀ j, a j ≠ 0 ∧ v (X₀ (a j)) ≤ R v) →


      ∀ i, v (vec r z a t i) ≤ exp (b v)) →
    (∀ v ∉ recv, ∀ y : Fin d → ZMod N,
      let z := hpOrbitInput Q basis β idx (Multiplicative.ofAdd y)
      Good (base z.2.1) mark →
      (∀ i k, ∀ x ∈ slopeWindow (mark i k) (aux i k), base z.2.1 i+x ≠ 0 →
        v (X (base z.2.1 i+x)) ≤ R v) →
      ∀ i k, let t := tor z.1 z.2.1 z.2.2 i k
             log (max 1 (max (v t) (v (t⁻¹)))) ≤ 66*δ v+14*log ((v ((M*N:ℕ):F))⁻¹)) →
    ∃ g : FinitePlace F → ℝ, (∀ v, 0 ≤ g v) ∧
      (∀ s, coefficientCost s g (fun _ => 0) ≤ B+(4*(log M₀+2*log (M*N:ℕ))+4*(log M₁+2*log (M*N:ℕ)))+P₁+66*D+15*log (M*N:ℕ)) ∧
    ∃ bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
      (∀ v r, ∑ j, (bad v j r).card ≤ Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (J i)) ∧
      ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y →
        ∀ i, v (manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (manyNodeDoubleSeparated (markedShort a₂ a₃) (markedShort g₂ g₃) base mark φ₀ φ₁ vec (fun r z _ t => tor r z (fun _ => t))) y i) ≤ Real.exp (g v) := by


  obtain ⟨M',hm',short⟩ := manyNodeAwayShortPair a₂ a₃ g₂ g₃
  obtain ⟨M₀,M₁,h₀,h₁,curve⟩ := manyNodeAwayCurve a₂ a₃ g₂ g₃ u w
  obtain ⟨P₁,hP,param⟩ := markedParameterFinite (fun i j => u (.inl i) j) (fun i j => w (.inl i) j)
  refine ⟨M',M₀,M₁,P₁,hm',h₀,h₁,hP,?_⟩
  intro F A₀ A₁ E _ _ _ _ _ _ _ _ _ d N _ idx P₀ Q hQ basis β₀ β base row mark aux
    φ₀ φ₁ inj₀ inj hn hu hw vec T _ pr κ sec hsec lift recv M hm hd b δ B D hb hδ cb cδ R X X₀ tor vb tb
  have models := short F φ₀ φ₁ inj₀ inj M N hm hd
  obtain ⟨hr,cr,_⟩ := markedFiniteRadius F M N hm (NeZero.pos N)
  obtain ⟨c,hc,cc,cpoint⟩ := curve F _ _ hr cr
  obtain ⟨p,hp,cp,ppoint⟩ := param F (markedShort g₂ g₃)
  refine manyNodeAwayDecodedRatio idx P₀ Q hQ basis β₀ β base row mark aux X₀ X R
    (fun v => (models v).1) (fun v => (models v).2) (markedShort a₂ a₃) (markedShort g₂ g₃)
    φ₀ φ₁ vec (fun r z _ t => tor r z (fun _ => t)) recv M hm b c p δ B _ P₁ D hb hc hp hδ cb cc cp cδ ?_
  intro v hv y r dec z a t hz ha ht hx win mov fix
  obtain ⟨left,right⟩ := cpoint φ₀ φ₁ inj₀ inj mark aux hn hu hw v r.val N (base z) a t
    (vec r z a t) (tor r z (fun _ => t)) hx win mov fix
  refine ⟨vb v hv y hz ha ht hx win mov fix,left,right,?_⟩
  intro good
  exact jetTorAway P₀ Q hQ basis β₀ β idx (markedShort g₂ g₃) base mark φ₁ (vec r z a t)
    pr κ sec hsec lift aux v M (p v) (δ v)
    (fun i j => ppoint i j _ (hu i j) (hw i j) v) y (tb v hv y) good win
#print axioms manyNodeAwayPhysical
end Q484.JointCrystal
