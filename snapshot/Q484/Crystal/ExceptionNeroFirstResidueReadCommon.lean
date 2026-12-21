import Q484.Crystal.ExceptionNeroFirstResidueRead
namespace Q484.Crystal.NeroFirstCopy
universe u
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency true
theorem firstReadCommon {O k K : Type u} [CommRing O] [Field k] [Field K]
    [Algebra O k] [Algebra k K] {ι : Type*} (a₀ : ι)
    (A : ι → WeierstrassCurve.Affine O) (Y : WeierstrassCurve.Affine k)
    (eq : ∀ a, (A a).map (algebraMap O k) = Y)
    (r : ∀ a, (A a).CoordinateRing →+* K) (t : ∀ a, pdInfinityRing (A a) →+* K)
    (i : Y.CoordinateRing →ₐ[k] K) (g : pdInfinityRing Y →ₐ[k] K)
    (hi : Function.Injective i) (hg : Function.Injective g)
    (hc : ∀ a x, r a (algebraMap O (A a).CoordinateRing x) = algebraMap k K (algebraMap O k x))
    (hc' : ∀ a x, t a (algebraMap O (pdInfinityRing (A a)) x) = algebraMap k K (algebraMap O k x))
    (hx : ∀ a, r a (traceFrobX (A a)) = i (traceFrobX Y))
    (hy : ∀ a, r a (traceFrobY (A a)) = i (traceFrobY Y))
    (ht : ∀ a, t a (traceFrobT (A a)) = g (traceFrobT Y))
    (hz : ∀ a, t a (traceFrobZ (A a)) = g (traceFrobZ Y))
    (b : ∀ a, pdInfinityRing (A a)) (e d : ∀ a, (A a).CoordinateRing)
    (hb : ∀ a, t a (b a) = t a₀ (b a₀))
    (he : ∀ a, r a (e a) = r a₀ (e a₀))
    (hd : ∀ a, r a (d a) = r a₀ (d a₀)) :
    ∃ (B : pdInfinityRing Y) (E D : Y.CoordinateRing),
      (∀ a, HEq ((traceCurveExtension (A a) k).infinity (b a)) B) ∧
      (∀ a, HEq ((traceCurveExtension (A a) k).affine (e a)) E) ∧
      (∀ a, HEq ((traceCurveExtension (A a) k).affine (d a)) D) := by
  choose B hB using fun a => firstReadInfinity (A a) Y (eq a) (t a) g (hc' a) (ht a) (hz a) (b a)
  choose E hE using fun a => firstReadAffine (A a) Y (eq a) (r a) i (hc a) (hx a) (hy a) (e a)
  choose D hD using fun a => firstReadAffine (A a) Y (eq a) (r a) i (hc a) (hx a) (hy a) (d a)
  refine ⟨B a₀,E a₀,D a₀,?_,?_,?_⟩
  · intro a
    exact (hB a).1.trans (heq_of_eq (hg ((hB a).2.trans ((hb a).trans (hB a₀).2.symm))))
  · intro a
    exact (hE a).1.trans (heq_of_eq (hi ((hE a).2.trans ((he a).trans (hE a₀).2.symm))))
  · intro a
    exact (hD a).1.trans (heq_of_eq (hi ((hD a).2.trans ((hd a).trans (hD a₀).2.symm))))
#print axioms firstReadCommon
end Q484.Crystal.NeroFirstCopy