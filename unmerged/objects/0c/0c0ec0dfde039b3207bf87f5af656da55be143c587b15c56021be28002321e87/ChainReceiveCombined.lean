import Q484.JointCrystal.ManyNodeReceiveSlices

namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.Division WeierstrassCurve.Affine NumberField Finset IsDedekindDomain
open scoped Classical NumberField
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
variable {I F K L Z A₀ A₁ : Type} [LinearOrder I] [Fintype I] [Field F] [NumberField F]
    [Field K] [NumberField K] [Algebra K F] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] [IsUltrametricDist L] [CompleteSpace L]
    [AddCommGroup Z] [AddCommGroup A₀] [AddCommGroup A₁]
    {d N : ℕ} [NeZero N] {J : I → Type} [∀ i, Fintype (J i)]
local notation "Vec" => (Fin 2 → ZMod N)
local notation "Blk" => CurveBoxBlock I
local notation "Grid" => (Fin d → ZMod N)
local notation "Idx" => I ⊕ (Bool × Fin 2)

theorem chainReceiveCombined (idx : Fin d ≃ Col I (PairIndex I))
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (cop : ¬p ∣ N)
    (place : Ideal (𝓞 K)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] L))
    (hs : ∀ t a, ‖σ t a‖ = ‖algebraMap F (receiveField F p place t) a‖)
    (P₀ Q : Z) (hQ : N • Q = P₀) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (base : I → Z →+ A₁)
    (proj : ∀ z : killedBy N Z, ∀ i, base i z.val = (β₁.symm ((basis z).1 i)).val)
    (g₂ g₃ : Bool → K) (M : Bool → WeierstrassCurve F) [∀ i, (M i).IsElliptic]
    [∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic]
    (h1 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₁ = 0)
    (h2 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₂ = 0)
    (h3 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₃ = 0)
    (h4 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₄ = -(M i).c₄/48)
    (h6 : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).a₆ = -(M i).c₆/864)
    (a1 : ∀ i v, ‖σ v (M i).a₁‖ ≤ 1) (a2 : ∀ i v, ‖σ v (M i).a₂‖ ≤ 1)
    (a3 : ∀ i v, ‖σ v (M i).a₃‖ ≤ 1) (a4 : ∀ i v, ‖σ v (M i).a₄‖ ≤ 1)
    (a6 : ∀ i v, ‖σ v (M i).a₆‖ ≤ 1)
    (φ₀ : A₀ →+ Point ((markedShort (g₂ false) (g₃ false)).baseChange F))
    (φ₁ : A₁ →+ Point ((markedShort (g₂ true) (g₃ true)).baseChange F))
    (inj₀ : Function.Injective φ₀) (inj₁ : Function.Injective φ₁)
    (mark : ∀ i, J i → A₁)
    (u t : ∀ i, J i → K) (hn : ∀ i j, (2:ℕ) • φ₁ (mark i j) ≠ 0)
    (hu : ∀ i j, markedX (φ₁ (mark i j)) = algebraMap K F (u i j))
    (ht : ∀ i j, markedY (φ₁ (mark i j)) = algebraMap K F (t i j))
    (C : ℝ) (hc : 0 ≤ C) (hp : (p:ℝ)^12 ≤ Real.exp C)
    (fixed : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => Empty)
      (fun _ => g₂ i) (fun _ => g₃ i) (fun _ j => j.elim) (fun _ j => j.elim) j))‖ ≤ Real.exp C)
    (marksBound : ∀ i v j, ‖σ v (algebraMap K F (curveCoefficient (K:=fun _ : Unit => J i)
      (fun _ => g₂ true) (fun _ => g₃ true) (fun _ => u i) (fun _ => t i) j))‖ ≤ Real.exp C)
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → Idx → F)
    (tor : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)
    {q D₀ : ℕ} {B H : ℝ} (hb : 0 ≤ B)
    (hq : Fintype.card Blk*(1+15*(∑ i, Fintype.card (J i))+D₀)*q ≤ N^2) :
    let recv := receivingPlaces F place
    let emb := fun v : ↥recv => σ ((receivingIndex F place).symm v)
    let cost := max (max (4*C) (Real.log ((p:ℝ)^12))) (max B H)
    let π := manyNodeReceiveBlock I
    let ok := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
        (fun z i => base i z) mark φ₀ φ₁ vec tor)
    (∀ (bad : ↥recv → Blk → ZMod N → Finset Vec),
      (∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).W i)‖ ≤ (p:ℝ)^12) →
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ‖emb v ((a y).B i)‖ ≤ Real.exp B) →
    (∃ bad : ↥recv → Blk → ZMod N → Finset Vec,
      (∀ v b r, (bad v b r).card ≤ D₀) ∧
      ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
        ∀ j, ‖emb v ((a y).Y i j)‖ ≤ Real.exp H ∧ ‖emb v (((a y).Y i j)⁻¹)‖ ≤ Real.exp H) →
    ∃ accept : ↥recv → Grid → Prop,
      (∀ v y, (univ.filter fun z => ¬accept v (y + curveSampleEmbed idx z)).card * q ≤
        Fintype.card (Blk → Vec)) ∧
      (∀ v : FinitePlace F, 0 ≤ receivingCost p cost v) ∧
      (∀ s : Finset (FinitePlace F), coefficientCost s (receivingCost p cost) (fun _ => 0) ≤ cost) ∧
      ∀ (v : ↥recv) y, accept v y → ∀ j,
        v.val (ratio (point (ok y) (a y)) j) ≤ Real.exp (receivingCost p cost v.val) := by
  intro recv emb cost π ok a vector units
  refine manyNodeReceiveRows idx p cop place σ hs ok a π (R:=4*C) hb hq
    (fun _ _ => rfl) ?_ vector units
  intro v i r
  let w := (receivingIndex F place).symm v
  let f := fun t => (σ t).toRingHom
  have pure₀ := manyNodePureSliceOfModel p (g₂ false) (g₃ false) f φ₀ inj₀ (M false)
    (h1 false) (h2 false) (h3 false) (h4 false) (h6 false)
    (a1 false) (a2 false) (a3 false) (a4 false) (a6 false) cop β₀ w C hc hp (fixed false w)
  have pure₁ := manyNodePureSliceOfModel p (g₂ true) (g₃ true) f φ₁ inj₁ (M true)
    (h1 true) (h2 true) (h3 true) (h4 true) (h6 true)
    (a1 true) (a2 true) (a3 true) (a4 true) (a6 true) cop β₁ w C hc hp (fixed true w)
  have marked (l : I) (s : ZMod N) := manyNodeCurveSliceOfModel p (g₂ true) (g₃ true) f φ₁ inj₁ (M true)
    (h1 true) (h2 true) (h3 true) (h4 true) (h6 true)
    (a1 true) (a2 true) (a3 true) (a4 true) (a6 true) cop β₁ w (s.val • base l Q)
    (Equiv.neg Vec) (mark l) (fun _ _ => 0) (u l) (t l) (hn l) (hu l) (ht l) C hc hp (marksBound l w)
  obtain ⟨cut,card,run⟩ := manyNodeReceiveDouble idx P₀ Q hQ basis β₀ β₁ base proj
    (markedShort (g₂ false) (g₃ false)) (markedShort (g₂ true) (g₃ true))
    mark φ₀ φ₁ vec tor (f w) p C pure₀ pure₁ marked i r
  exact ⟨cut,card,fun y _ => run y⟩

#print axioms chainReceiveCombined
end Q484.JointCrystal
