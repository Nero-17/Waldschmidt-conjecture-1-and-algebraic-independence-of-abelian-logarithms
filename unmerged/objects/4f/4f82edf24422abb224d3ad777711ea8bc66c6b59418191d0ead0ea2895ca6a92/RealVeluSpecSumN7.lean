import Q484.Crystal.RealVeluSpecialN7
namespace Q484.Crystal.NeroFirstCopy
open Q484.Height Q484.MixedSlots Q484.CrystalFull WeierstrassCurve WeierstrassCurve.Affine
set_option maxHeartbeats 4500000

theorem firstDeuringRealVeluSpecSumN7 {k : Type} [Field k] [DecidableEq k]
    [Infinite k] [IsAlgClosed k] [CharP k 3] [PerfectRing k 3]
    (U : WeierstrassCurve k) [U.IsElliptic]
    (hu : U = ⟨0,0,0,-1,0⟩) (a : k) (ha : a ^ 2 = -1)
    {α : Type} (spec : α → WeierstrassCurve k) [∀ z, (spec z).IsElliptic]
    (ss : ∀ z (P : (spec z).toAffine.Point), (3 : ℕ) • P = 0 → P = 0)
    (z : α) (j : Fin 4)
    [DecidableEq (spec z).toAffine.FunctionField] [DecidableEq U.toAffine.FunctionField]
    (count : TraceTorsionCount.{0} 3) (mul : TraceMultiplyDegree 3 U.toAffine)
    (law : TraceGenericFiber k)
    {G : Type} [AddCommGroup G] (r : G →+ (spec z).toAffine.Point)
    (H : AddSubgroup G) [Fintype H]
    (good : ∃ e : killedBy 4900 G ≃+ killedBy 4900 (spec z).toAffine.Point,
      ∀ x, (e x).val = r x.val) :
    let ζ := (specialN7ZetaEnd U hu).val
    let J := (specialN7JEnd U hu a ha).val
    let β := firstPeriodPointMaps J (firstPeriodPointW ζ) j
    let src := (specialN7Identify (show spec z = spec z from rfl)).trans (specialN7Pick spec U hu ss z)
    let φ := β.comp src.toAddMonoidHom
    (∀ x, x ∈ H ↔ 4900 • x = 0 ∧ β (src (r x)) = 0) →
    ∃ (A : TraceAtlas (spec z).toAffine) (C : TraceAtlas U.toAffine)
      (pull : U.toAffine.FunctionField →ₐ[k] (spec z).toAffine.FunctionField),
      tracePullEval A φ pull ∧
      (letI := pull.toRingHom.toAlgebra
       Module.finrank U.toAffine.FunctionField (spec z).toAffine.FunctionField =
         firstDenominator j ^ 2) ∧
    Finite φ.ker ∧ Nat.card φ.ker = firstDenominator j ^ 2 ∧
    Nat.card H = firstDenominator j ^ 2 ∧
    ∃ a b c d e : k, a ≠ 0 ∧ c ≠ 0 ∧ c^2 = a^3 ∧
      ∀ P : (spec z).toAffine.Point, φ P ≠ 0 →
      (∑ i : H, affineCoords (spec z).toAffine (P + r i.val) false) =
        a * affineCoords U.toAffine (φ P) false + b ∧
      (∑ i : H, affineCoords (spec z).toAffine (P + r i.val) true) =
        c * affineCoords U.toAffine (φ P) true + d * affineCoords U.toAffine (φ P) false + e := by
  classical
  intro ζ J β src φ hH
  obtain ⟨A⟩ := trace_atlas (spec z).toAffine
  obtain ⟨C⟩ := trace_atlas U.toAffine
  obtain ⟨pull,ev,degree,fin,_,inst,card,a₀,b₀,c₀,d₀,e₀,ha₀,hc₀,rel,pts⟩ :=
    firstDeuringRealVeluSpecialN7 (spec z) U A C hu a ha spec ss z rfl j count mul law
  letI : Fintype (Multiplicative φ.ker) := inst
  obtain ⟨cycl,twist,jj,_⟩ := specialN7Canonical U hu a ha
  obtain ⟨ww,anti⟩ := firstPeriodPointRelations ζ J cycl twist
  have order := firstPeriodLocalOrder J (firstPeriodPointW ζ) jj ww anti
    (count _ U 25 (by decide) (by decide)) (count _ U 196 (by decide) (by decide))
    (count _ U (25^2) (by decide) (by decide)) (count _ U (196^2) (by decide) (by decide))
  obtain ⟨f,hf⟩ := firstPeriodVeluKernelEquiv j r src β H hH good (order j)
  let t : H ≃ Multiplicative φ.ker :=
    { toFun := fun h => Multiplicative.ofAdd (f h)
      invFun := fun h => f.symm h.toAdd
      left_inv := fun h => f.symm_apply_apply h
      right_inv := fun h => by
        change Multiplicative.ofAdd (f (f.symm h.toAdd)) = h
        rw [f.apply_symm_apply]
        rfl }
  refine ⟨A,C,pull,ev,degree,fin,card,(Nat.card_congr f.toEquiv).trans card,a₀,b₀,c₀,d₀,e₀,ha₀,hc₀,rel,?_⟩
  intro P hp
  have sums (flag : Bool) :
      (∑ h : H, affineCoords (spec z).toAffine (P + r h.val) flag) =
      ∑ i : Multiplicative φ.ker, affineCoords (spec z).toAffine (P + (i.toAdd : (spec z).toAffine.Point)) flag := by
    apply Fintype.sum_equiv t
    intro h
    change affineCoords (spec z).toAffine (P + r h.val) flag =
      affineCoords (spec z).toAffine (P + (f h).val) flag
    rw [hf h]
  exact ⟨(sums false).trans (pts P hp).1,(sums true).trans (pts P hp).2⟩
#print axioms firstDeuringRealVeluSpecSumN7
end Q484.Crystal.NeroFirstCopy
