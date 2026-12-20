import Q484.HeightFull.ChosenJinShiftSize
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical PeriodPair
variable {K L : Type} [Field K] [Countable K] [DecidableEq K] [Field L] [DecidableEq L]
set_option maxHeartbeats 2200000
theorem chosenJinShiftAny (M : WeierstrassCurve K) {N : ℕ} [NeZero N]
    (card : Nat.card (killedBy N M.toAffine.Point) = N^2)
    (g : K →+* L) (f : K →+* ℂ)
    (Λ : PeriodPair)
    (π : ℂ →+ (M.map f).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      ℘[Λ] z = affineCoords (M.map f).toAffine (π z) false + (M.map f).b₂/12 ∧
      ℘'[Λ] z = 2*affineCoords (M.map f).toAffine (π z) true +
        (M.map f).a₁*affineCoords (M.map f).toAffine (π z) false + (M.map f).a₃)
    (surj : Function.Surjective π) :
    Nat.card {a : (M.map g).toAffine.Point // N • a = 0} = N^2 := by
  letI : Algebra K L := g.toAlgebra
  let P := WeierstrassCurve.Affine.Point.map (W' := M.toAffine) (Algebra.ofId K L)
  have hi := WeierstrassCurve.Affine.Point.map_injective (W' := M.toAffine) (Algebra.ofId K L)
  have inj : Function.Injective (torsionProjection N P) :=
    fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  suffices onto : Function.Surjective (torsionProjection N P) from
    (Nat.card_congr (Equiv.ofBijective _ ⟨inj,onto⟩)).symm.trans card
  rintro ⟨a,ha⟩
  cases a with
  | zero => exact ⟨0,Subtype.ext (map_zero P)⟩
  | some x y h =>
    let S := IntermediateField.adjoin K ({x,y} : Set L)
    have size : Cardinal.mk S ≤ Cardinal.mk ℂ := by
      apply (IntermediateField.cardinalMk_adjoin_le K ({x,y} : Set L)).trans
      rw [Cardinal.mk_complex]
      haveI : Countable (↥({x,y} : Set L)) := (Set.toFinite _).countable.to_subtype
      exact (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl).trans
        Cardinal.aleph0_lt_continuum.le
    let u : S := ⟨x,IntermediateField.subset_adjoin K _ (by simp)⟩
    let v : S := ⟨y,IntermediateField.subset_adjoin K _ (by simp)⟩
    let E := M.map (algebraMap K S)
    have hn : E.toAffine.Nonsingular u v := by
      rw [← WeierstrassCurve.Affine.map_nonsingular E.toAffine (S.val.toRingHom.injective)]
      exact h
    let b := WeierstrassCurve.Affine.Point.some u v hn
    let r := WeierstrassCurve.Affine.Point.map (W' := M.toAffine) S.val
    have ri := WeierstrassCurve.Affine.Point.map_injective (W' := M.toAffine) S.val
    have hb : N • b = 0 := ri ((map_nsmul r N b).trans (ha.trans (map_zero r).symm))
    obtain ⟨j,ext⟩ := receiveEmbedding f (algebraMap K S) size
    have periods : JetModelLayerPeriods E := by
      refine ⟨j,Λ,?_⟩
      have eq : E.map j = M.map f := by rw [← ext]; rfl
      rw [eq]
      exact ⟨π,ker,coord,surj⟩
    obtain ⟨finite,upper⟩ := jetModelPeriodBound E periods (Nat.pos_of_ne_zero (NeZero.ne N))
    let t := WeierstrassCurve.Affine.Point.map (W' := M.toAffine) (Algebra.ofId K S)
    have ti := WeierstrassCurve.Affine.Point.map_injective (W' := M.toAffine) (Algebra.ofId K S)
    have ii : Function.Injective (torsionProjection N t) :=
      fun _ _ eq => Subtype.ext (ti (congrArg Subtype.val eq))
    letI : Finite (killedBy N (M.toAffine.baseChange S).Point) := finite
    have bij := (Nat.bijective_iff_injective_and_card (torsionProjection N t)).mpr
      ⟨ii,le_antisymm (Nat.card_le_card_of_injective _ ii) (upper.trans card.ge)⟩
    obtain ⟨a,eq⟩ := bij.2 ⟨b,hb⟩
    have eq' : t a.val = b := congrArg Subtype.val eq
    have comp : P a.val = r (t a.val) := by cases a.val <;> rfl
    exact ⟨a,Subtype.ext (comp.trans (congrArg r eq'))⟩
#print axioms chosenJinShiftAny
end Q484.HeightGrid
namespace Q484.HeightGrid
open Q484.Height Q484.HeightFull Q484.HeightDisk Q484.Crystal Q484.CrystalFull
open scoped Classical
variable {K L : Type} [NormedField K] [CharZero K] [NontriviallyNormedField L] [CharZero L]
  [CompleteSpace L] [IsUltrametricDist L]
set_option maxHeartbeats 2600000
variable [DecidableEq K]
open scoped PeriodPair
theorem chosenJinShiftSizeAny (D₀ : WeierstrassCurve.Affine K) (M : WeierstrassCurve K)
    [M.IsElliptic] [D₀.IsElliptic] {N : ℕ} [NeZero N]
    (a1 : D₀.a₁ = 0) (a2 : D₀.a₂ = 0) (a3 : D₀.a₃ = 0)
    (a4 : D₀.a₄ = -M.c₄/48) (a6 : D₀.a₆ = -M.c₆/864)
    {B : Type} [AddCommGroup B]
    (φ : B ≃+ D₀.Point) (lab : killedBy N B ≃+ ZMod N × ZMod N)
    (g : K →+* L) [(M.map g).IsElliptic] [Countable K] (f : K →+* ℂ)
    (Λ : PeriodPair)
    (π : ℂ →+ (M.map f).toAffine.Point) (ker : ∀ z, π z = 0 ↔ z ∈ Λ.lattice)
    (coord : ∀ z ∉ Λ.lattice,
      ℘[Λ] z = affineCoords (M.map f).toAffine (π z) false + (M.map f).b₂/12 ∧
      ℘'[Λ] z = 2*affineCoords (M.map f).toAffine (π z) true +
        (M.map f).a₁*affineCoords (M.map f).toAffine (π z) false + (M.map f).a₃)
    (surj : Function.Surjective π) :
    let s4 : g D₀.a₄ = -(M.map g).c₄/48 := by rw [a4,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₄]
    let s6 : g D₀.a₆ = -(M.map g).c₆/864 := by rw [a6,map_div₀,map_neg,map_ofNat,WeierstrassCurve.map_c₆]
    let inc := (rankArchDiskLong D₀ g (M.map g) a1 a2 a3 s4 s6).comp φ.toAddMonoidHom
    Function.Injective inc ∧ Nat.card {a : (M.map g).toAffine.Point // N • a = 0} = N^2 := by
  intro s4 s6 inc
  have card : Nat.card (killedBy N D₀.Point) = N^2 := by
    rw [Nat.card_congr ((centerRestrict N φ).symm.trans lab).toEquiv,
      Nat.card_prod,Nat.card_eq_fintype_card,ZMod.card,pow_two]
  exact ⟨(rankArchDiskLong_spec D₀ g (M.map g) a1 a2 a3 s4 s6).1.comp φ.injective,
    chosenJinShiftAny M ((Nat.card_congr (centerRestrict N
      (gridModelEquiv M.toAffine D₀ a1 a2 a3 a4 a6)).toEquiv).trans card) g f Λ π ker coord surj⟩
#print axioms chosenJinShiftSizeAny
end Q484.HeightGrid
