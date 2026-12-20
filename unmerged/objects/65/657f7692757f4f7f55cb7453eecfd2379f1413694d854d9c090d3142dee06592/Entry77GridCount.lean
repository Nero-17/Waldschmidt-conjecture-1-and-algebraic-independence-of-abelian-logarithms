import Q484.Katz.Entry77GridBasisMatched
import Q484.CrystalFull.JetModelJin
import Q484.CrystalFull.JetModelDivisionBound
namespace Q484.Katz
open Q484.Height Q484.JointCrystal Q484.Height.ComplexFactor Q484.Mixed Q484.Height.MarkedProjection
open Q484.CrystalFull Q484.Crystal Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {L F K : Type} [Field L] [Field F] [Field K] [CharZero K]
    [Algebra L F] [Algebra F ℂ] [Algebra F K] [DecidableEq F] [DecidableEq K]
    (W : WeierstrassCurve.Affine L)
variable (U : WeierstrassCurve K) [U.IsElliptic] [(((W.baseChange F).baseChange K)).IsElliptic]
    (h1 : (((W.baseChange F).baseChange K)).a₁ = 0) (h2 : (((W.baseChange F).baseChange K)).a₂ = 0) (h3 : (((W.baseChange F).baseChange K)).a₃ = 0)
    (h4 : (((W.baseChange F).baseChange K)).a₄ = -U.c₄/48) (h6 : (((W.baseChange F).baseChange K)).a₆ = -U.c₆/864)
    (π : ℂ →+ (((W.baseChange F).baseChange ℂ)).Point) (Λ : ℤ × ℤ →+ ℂ)
    (sur : Function.Surjective π) (inj : Function.Injective Λ)
    (ker : ∀ z, π z = 0 ↔ ∃ a, Λ a = z)
    (N : ℕ) [NeZero N]

    (coords : ∀ P : killedBy N ((W.baseChange F).baseChange ℂ).Point, ∀ j,
      affineCoords ((W.baseChange F).baseChange ℂ) P.val j ∈ Set.range (algebraMap F ℂ))

include sur inj ker coords in
theorem entry77GridCountComplex :
    Nat.card (killedBy N (W.baseChange F).Point) = N^2 := by
  let m := complexPointEmbedding W F
  have hm : Function.Injective m := complexPointEmbedding_injective W F
  have lift (P : ((W.baseChange F).baseChange ℂ).Point) (hp : N • P = 0) :
      ∃ Q, m Q = P := by
    cases P with
    | zero => exact ⟨0,map_zero m⟩
    | some x y hn =>
      have hh := coords ⟨.some x y hn,hp⟩
      have hx : x ∈ Set.range (algebraMap F ℂ) := hh false
      have hy : y ∈ Set.range (algebraMap F ℂ) := hh true
      obtain ⟨a,rfl⟩ := hx
      obtain ⟨b,rfl⟩ := hy
      exact ⟨.some a b (((W.baseChange F).map_nonsingular (algebraMap F ℂ).injective a b).mp hn),rfl⟩
  have bij : Function.Bijective (torsionProjection N m) := by
    refine ⟨fun _ _ h => Subtype.ext (hm (congrArg Subtype.val h)),?_⟩
    intro P
    obtain ⟨Q,hQ⟩ := lift P.val P.property
    have h : N • Q = 0 := by
      apply hm
      rw [map_nsmul,hQ,map_zero]
      exact P.property
    exact ⟨⟨Q,h⟩,Subtype.ext hQ⟩
  exact (Nat.card_congr (Equiv.ofBijective _ bij)).trans
    (complexTorsion_card_of_basis N (periodBasis π Λ sur inj ker N (NeZero.ne N)) (NeZero.ne N))

include h1 h2 h3 h4 h6 in
theorem entry77GridCountLocal
    (ha : Nat.card (killedBy N (W.baseChange F).Point) = N^2) :
    Nat.card (killedBy N U.toAffine.Point) = N^2 := by
  let b := gridModelEquiv U.toAffine ((W.baseChange F).baseChange K) h1 h2 h3 h4 h6
  let m := WeierstrassCurve.Affine.Point.baseChange (W' := W.baseChange F) F K
  have hm : Function.Injective m := by
    refine (injective_iff_map_eq_zero m).mpr ?_
    rintro (_ | ⟨x,y,h⟩) he
    · rfl
    · cases he
  let f := b.symm.toAddMonoidHom.comp m
  have hf : Function.Injective f := b.symm.injective.comp hm
  obtain ⟨fin,le⟩ := jetModelDivisionBound U N (Nat.cast_ne_zero.mpr (NeZero.ne N)) (fun n _ => jetModelJin U n)
  letI : Finite (killedBy N U.toAffine.Point) := fin
  refine le_antisymm le ?_
  rw [← ha]
  exact Nat.card_le_card_of_injective (torsionProjection N f)
    (fun _ _ h => Subtype.ext (hf (congrArg Subtype.val h)))

include h1 h2 h3 h4 h6 sur inj ker coords in
theorem entry77GridCount {d : ℕ} (h : Fin d ≃ Letter Unit)
    (A : Frame ℂ) (V : Unit → Frame ℂ)
    (hΛ₀ : Λ (1,0) = 2 * Real.pi * Complex.I * (V ())⁻¹ 0 0)
    (hΛ₁ : Λ (0,1) = 2 * Real.pi * Complex.I * (V ())⁻¹ 0 1)
    (E : Entry77Axes → EllipticChart Entry77Labels)
    (aff : ∀ i z, (E (some (),i)).S z ≠ 0 → ∃ h,
      π z = .some ((E (some (),i)).X z) ((E (some (),i)).Y z/2) h) :
    ∃ e : (Fin 2 → ZMod N) ≃+ killedBy N U.toAffine.Point,
      (∀ t, t ≠ 0 →
      ∃ x y : F,
        (∃ h, π ((N : ℚ)⁻¹ • Λ ((t 0).val,(t 1).val)) =
          .some (algebraMap F ℂ x) (algebraMap F ℂ y) h) ∧
        (∃ h, gridModelEquiv U.toAffine ((W.baseChange F).baseChange K) h1 h2 h3 h4 h6 (e t).val =
          .some (algebraMap F K x) (algebraMap F K y) h)) ∧
      ∀ (x : Multiplicative (Fin (d+1) → ZMod N)) (w : Values (F:=F) Entry77Labels),
      GridManyValues (algebraMap F ℂ) w (periodForms (manyPairIndex h) (manyPairPeriod h A V)
        (fun _ => false)) E (entry77GridArg x) →
      let P := fun i => (e (entry77GridColumn h x.toAdd (some (),i))).val
      (∀ i, algebraMap F K (w.W (some (),i)) = affineCoords U.toAffine (P i) false + U.b₂/12) ∧
      (∀ i, algebraMap F K (w.W' (some (),i)) = 2*affineCoords U.toAffine (P i) true +
        U.a₁*affineCoords U.toAffine (P i) false + U.a₃) := by
  have ha := entry77GridCountComplex W π Λ sur inj ker N coords
  have hk := entry77GridCountLocal W U h1 h2 h3 h4 h6 N ha
  exact entry77GridBasisMatched W U h1 h2 h3 h4 h6 π Λ sur inj ker N ha hk h A V hΛ₀ hΛ₁ E aff

#print axioms entry77GridCount
end Q484.Katz
