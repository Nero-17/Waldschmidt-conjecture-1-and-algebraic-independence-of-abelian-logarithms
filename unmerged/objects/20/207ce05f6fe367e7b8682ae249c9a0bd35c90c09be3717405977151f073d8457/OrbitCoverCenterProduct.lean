import Q484.HeightFull.OrbitCoverCenterLabels
import Q484.Height.SchemeFibre
import Q484.Height.MarkedKummer

namespace Q484.Height
variable {I A T : Type} [LinearOrder I] [AddCommGroup A] [AddCommGroup T]
  {H : PairIndex I → Type} [∀ j, AddCommGroup (H j)]
  (p : ∀ j, H j →+ A) (e : T ≃+ fibreGroup p) (N : ℕ)
  (β : killedBy N A ≃+ ZMod N × ZMod N)
  (line : ∀ j, ((ZMod N × ZMod N) × ZMod N) ≃+ killedBy N (H j))
  (proj : ∀ j a m, p j (line j (a,m)).val = (β.symm a).val)

include proj in
theorem center_product_basis :
    ∃ basis : killedBy N T ≃+ TorsionCoords I N,
      (∀ x i, (e (basis.symm x).val).val.1 i = (β.symm (x.1 i)).val) ∧
      ∀ x j, (e (basis.symm x).val).val.2 j = (line j (x.1 j.val.1,x.2 j)).val := by
  let r (x : TorsionCoords I N) : fibreGroup p :=
    ⟨(fun i => (β.symm (x.1 i)).val, fun j => (line j (x.1 j.val.1,x.2 j)).val),
      fun j => proj j _ _⟩
  have hr (x) : N • r x = 0 := by
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact (β.symm (x.1 i)).property
    · funext j
      exact (line j (x.1 j.val.1,x.2 j)).property
  let f : TorsionCoords I N →+ killedBy N T := {
    toFun x := ⟨e.symm (r x), by rw [show e.symm (r x) ∈ killedBy N T ↔
      N • e.symm (r x) = 0 from Iff.rfl, ← map_nsmul,hr,map_zero]⟩
    map_zero' := by
      have hz : r 0 = 0 := by
        apply Subtype.ext
        apply Prod.ext
        · funext i
          exact congrArg Subtype.val (map_zero β.symm)
        · funext j
          exact congrArg Subtype.val (map_zero (line j))
      apply Subtype.ext
      exact (congrArg e.symm hz).trans (map_zero _)
    map_add' x y := by
      have h : r (x+y) = r x + r y := by
        apply Subtype.ext
        apply Prod.ext
        · funext i
          exact congrArg Subtype.val (map_add β.symm (x.1 i) (y.1 i))
        · funext j
          exact congrArg Subtype.val (map_add (line j) (x.1 j.val.1,x.2 j) (y.1 j.val.1,y.2 j))
      apply Subtype.ext
      exact (congrArg e.symm h).trans (map_add _ _ _) }
  have ef (x) : e (f x).val = r x := e.apply_symm_apply _
  have inj : Function.Injective f := by
    intro x y h
    have he := (ef x).symm.trans ((congrArg (fun z => e (Subtype.val z)) h).trans (ef y))
    apply Prod.ext
    · funext i
      exact β.symm.injective (Subtype.ext (congrArg (fun z => z.val.1 i) he))
    · funext j
      exact congrArg Prod.snd ((line j).injective
        (Subtype.ext (congrArg (fun z => z.val.2 j) he)))
  have sur : Function.Surjective f := by
    intro y
    let b : killedBy N (fibreGroup p) := torsionProjection N e.toAddMonoidHom y
    let a (i : I) : killedBy N A := torsionProjection N
      ((Pi.evalAddMonoidHom _ i).comp (fibreProjection p)) b
    let c (j : PairIndex I) := torsionProjection N (fibreComponent p j) b
    let z (j) := (line j).symm (c j)
    have hz (j) : β (a j.val.1) = (z j).1 := by
      apply β.symm.injective
      rw [AddEquiv.symm_apply_apply]
      apply Subtype.ext
      rw [← proj j _ (z j).2,Prod.mk.eta]
      unfold z
      rw [AddEquiv.apply_symm_apply]
      exact (b.val.property j).symm
    refine ⟨(fun i => β (a i),fun j => (z j).2),Subtype.ext (e.injective ?_)⟩
    rw [ef]
    apply Subtype.ext
    apply Prod.ext
    · funext i
      exact congrArg Subtype.val (β.symm_apply_apply (a i))
    · funext j
      change (line j (β (a j.val.1),(z j).2)).val = _
      rw [hz,Prod.mk.eta]
      exact congrArg Subtype.val ((line j).apply_symm_apply (c j))
  refine ⟨(AddEquiv.ofBijective f ⟨inj,sur⟩).symm,?_,?_⟩
  · intro x i
    exact congrArg (fun z => z.val.1 i) (ef x)
  · intro x j
    exact congrArg (fun z => z.val.2 j) (ef x)

end Q484.Height
