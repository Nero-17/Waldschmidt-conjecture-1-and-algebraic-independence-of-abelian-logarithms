import Q484.HeightFull.GridRootSection
import Q484.HeightFull.OrbitCoverCenterProduct
namespace Q484.Height
variable {I U H A L : Type} [LinearOrder I] [AddCommGroup U] [AddCommGroup H]
  [AddCommGroup A] [Field L]
set_option maxHeartbeats 2400000

theorem gridRootTorsion (N : ℕ) (D : PointBiextension A L) (P : PairIndex I → A)
    (φ : H →+ A) (basePt : I → U →+ H) (liftT : ∀ j, U →+ D.H (P j))
    (proj : ∀ j x, D.π (P j) (liftT j x) = φ (basePt j.val.1 x))
    (inj : ∀ x y, N • x = 0 → N • y = 0 → (∀ i, basePt i x = basePt i y) → (∀ j, liftT j x = liftT j y) → x = y)
    (sur : ∀ (a : I → H) (b : ∀ j, D.H (P j)), (∀ i, N • a i = 0) → (∀ j, N • b j = 0) → (∀ j, D.π (P j) (b j) = φ (a j.val.1)) →
      ∃ x, N • x = 0 ∧ (∀ i, basePt i x = a i) ∧ ∀ j, liftT j x = b j)
    (β : killedBy N H ≃+ ZMod N × ZMod N) (root : ZMod N ≃+ killedBy N (Additive Lˣ))
    (spl : ∀ j, (killedBy N A × killedBy N (Additive Lˣ)) ≃+ killedBy N (D.H (P j)))
    (hs : ∀ j a m, D.π (P j) (spl j (a,m)).val = a.val) :
    ∃ basis : killedBy N U ≃+ TorsionCoords I N,
      (∀ r i, basePt i (basis.symm r).val = (β.symm (r.1 i)).val) ∧
      ∀ r j, liftT j (basis.symm r).val =
        (spl j (torsionProjection N φ (β.symm (r.1 j.val.1)),root (r.2 j))).val := by
  let a (r : TorsionCoords I N) (i : I) := β.symm (r.1 i)
  let b (r : TorsionCoords I N) (j : PairIndex I) :=
    spl j (torsionProjection N φ (a r j.val.1),root (r.2 j))
  choose x ht hx hy using fun r => sur (fun i => (a r i).val) (fun j => (b r j).val)
    (fun i => (a r i).property) (fun j => (b r j).property)
    (fun j => hs j _ _)
  let f : TorsionCoords I N →+ killedBy N U := AddMonoidHom.mk' (fun r => ⟨x r,ht r⟩) (by
    intro r s
    apply Subtype.ext
    change x (r+s) = x r + x s
    refine inj _ _ (ht _) (by rw [smul_add,ht,ht,zero_add]) ?_ ?_
    · intro i
      rw [map_add,hx,hx,hx]
      exact congrArg Subtype.val (map_add β.symm (r.1 i) (s.1 i))
    · intro j
      rw [map_add,hy,hy,hy]
      suffices b (r+s) j = b r j + b s j from congrArg Subtype.val this
      unfold b a
      rw [← map_add]
      simp only [Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add])
  have fi : Function.Injective f := by
    intro r s h
    have e : x r = x s := congrArg Subtype.val h
    apply Prod.ext
    · funext i
      exact β.symm.injective (Subtype.ext ((hx r i).symm.trans ((congrArg (basePt i) e).trans (hx s i))))
    · funext j
      have hb : b r j = b s j := Subtype.ext ((hy r j).symm.trans ((congrArg (liftT j) e).trans (hy s j)))
      exact root.injective (congrArg Prod.snd ((spl j).injective hb))
  have fs : Function.Surjective f := by
    intro y
    let c i := torsionProjection N (basePt i) y
    let d j := (spl j).symm (torsionProjection N (liftT j) y)
    let r : TorsionCoords I N := (fun i => β (c i),fun j => root.symm (d j).2)
    have ha (i) : a r i = c i := β.symm_apply_apply _
    refine ⟨r,Subtype.ext (inj (x r) y.val (ht r) y.property ?_ ?_)⟩
    · intro i
      rw [hx,ha]
      rfl
    · intro j
      have hd : (d j).1 = torsionProjection N φ (c j.val.1) := by
        apply Subtype.ext
        rw [← hs j _ (d j).2,Prod.mk.eta]
        unfold d
        rw [AddEquiv.apply_symm_apply]
        exact proj j y.val
      rw [hy]
      unfold b
      rw [ha,← hd,show root (r.2 j) = (d j).2 from root.apply_symm_apply _,Prod.mk.eta]
      exact congrArg Subtype.val ((spl j).apply_symm_apply _)
  exact ⟨(AddEquiv.ofBijective f ⟨fi,fs⟩).symm,hx,hy⟩

#print axioms gridRootTorsion
end Q484.Height

