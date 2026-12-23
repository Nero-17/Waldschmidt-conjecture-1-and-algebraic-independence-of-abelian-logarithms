import Q484.CrystalFull.LiftGraph

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial IsLocalRing Filter
set_option maxHeartbeats 1600000

/- U15comm, at the final good → graph argument of u15SameFieldPointPullback,
   use fun z hz => graphAt z hz.1 (fun j => (hz.2.2 j).1), with graphAt
   the conclusion below. Supply W,hD,U,b,gb from the same integral model
   and its descended graph. The integral cleared equation eq and the
   specialized local chord law law still require the graph construction.
   Neither the point realization nor crystalline comparison is assumed here. -/
theorem u15SpecializedGoodGraph {R : Type*} [CommRing R] [IsLocalRing R]
    [DecidableEq (ResidueField R)]
    (W : WeierstrassCurve R) (D : WeierstrassCurve (ResidueField R))
    (hD : W.map (residue R) = D) [D.toAffine.IsElliptic] [Infinite D.toAffine.Point]
    (U : Bool × Bool → MvPolynomial Bool R) (b : AddMonoid.End D.toAffine.Point)
    (gb : represents D (MvPolynomial.map (residue R) ∘ U) b)
    (eq : planeEquation W ∣ planeCleared W (U (false,false)) (U (true,false))
      (U (false,true)) (U (true,true))) :
    let P := fun j => MvPolynomial.map (residue R) (U (false,j))
    let Q := fun j => MvPolynomial.map (residue R) (U (true,j))
    (∀ x u, onGraph D.toAffine P Q x u → ∀ᶠ y in cofinite, ∀ v w,
      onGraph D.toAffine P Q y v → onGraph D.toAffine P Q (x+y) w → w = u + v) →
    ∀ x : D.toAffine.Point, x ≠ 0 →
      (∀ j, MvPolynomial.eval (affineCoords D.toAffine x) (Q j) ≠ 0) →
      onGraph D.toAffine P Q x (b x) := by
  subst D
  intro P Q law
  let E := (W.map (residue R)).toAffine
  have base : ∀ᶠ y in cofinite, onGraph E P Q y (b y) := gb
  obtain ⟨z,hz⟩ := base.exists
  have nz : ∀ i, ∃ y ∈ affineOpen E,
      MvPolynomial.eval (affineCoords E y) (Q i) ≠ 0 :=
    fun i => ⟨z,hz.1,hz.2.1 i⟩
  obtain ⟨dom,_,F,hF⟩ := specialized_partial_map (residue R) W
    (fun i => U (false,i)) (fun i => U (true,i)) eq nz
  intro x hx hq
  have hx' : x ∈ dom := (hF x).1.mpr ⟨hx,hq⟩
  have graph : onGraph E P Q x (F x) := ⟨hx,hq,(hF x).2 hx'⟩
  have shift : ∀ᶠ y in cofinite, onGraph E P Q (x+y) (b (x+y)) := by
    have fin : Set.Finite {y : E.Point | ¬ onGraph E P Q y (b y)} := base
    change Set.Finite {y : E.Point | ¬ onGraph E P Q (x+y) (b (x+y))}
    exact fin.preimage ((show Set.InjOn (fun y : E.Point => x + y) Set.univ from
      fun _ _ _ _ h => add_left_cancel h).mono (Set.subset_univ _))
  obtain ⟨y,hy,hxy,hyLaw⟩ := (base.and (shift.and (law x (F x) graph))).exists
  have h := hyLaw (b y) (b (x+y)) hy hxy
  rw [map_add] at h
  have same : b x = F x := add_right_cancel h
  rw [same]
  exact graph

#print axioms u15SpecializedGoodGraph
end Q484.CrystalFull
