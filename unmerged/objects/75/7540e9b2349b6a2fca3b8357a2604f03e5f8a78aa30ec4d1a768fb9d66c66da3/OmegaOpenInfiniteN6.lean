import Q484.Unnumbered.OmegaNonzeroN6
import Q484.Geometry.OrbitDense
import Q484.Curve.StollScheme
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Curve Q484.Rank
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option maxHeartbeats 1200000

theorem omegaOpenInfiniteN6 (E : AbelianVariety ℚ) (c : CubicRepresentatives E)
    [IsIntegral (powerBaseObject E).variety.left]
    (U : (powerBaseObject E).variety.left.Opens)
    (hu : (U : Set (powerBaseObject E).variety.left).Nonempty) :
    Set.Infinite {x : (powerBaseObject E).points |
      pointSupport (powerBaseObject E).variety x.toMul ∈ U} := by
  let A := powerBaseObject E
  let f : A.points → A.variety.left := fun x => pointSupport A.variety x.toMul
  let genericPt := genericPoint A.variety.left
  have hc : closure ({genericPt} : Set A.variety.left) = Set.univ :=
    (IrreducibleSpace.isIrreducible_univ A.variety.left).closure_genericPoint isClosed_univ
  have hg : genericPt ∈ U := by
    obtain ⟨x,hx⟩ := hu
    have h : x ∈ closure ({genericPt} : Set A.variety.left) := by rw [hc]; exact Set.mem_univ _
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp h _ U.isOpen hx
    exact (Set.mem_singleton_iff.mp hy') ▸ hy
  have hclosed (x : A.points) : IsClosed ({f x} : Set A.variety.left) :=
    show pointSupport A.variety x.toMul ∈ closedPoints A.variety.left from
      (stoll_support_range A.variety) ▸ Set.mem_range_self x.toMul
  have hne (x : A.points) : f x ≠ genericPt := by
    intro h
    have hh := hc
    rw [← h,(hclosed x).closure_eq] at hh
    have hall (z : A.points) : z = x := by
      apply Additive.toMul.injective
      apply stoll_support_injective A.variety
      exact Set.mem_singleton_iff.mp (hh.symm ▸ (Set.mem_univ (f z)) :
        f z ∈ ({f x} : Set A.variety.left))
    obtain ⟨z,hz⟩ := omega_nonzero E c
    exact hz ((hall z).trans (hall 0).symm)
  intro hfin
  let s : Set A.points := {x | f x ∈ U}
  have hcl : IsClosed (f '' s) := by
    have hs : s.Finite := hfin
    clear hfin
    suffices ∀ (t : Set A.points), t.Finite → IsClosed (f '' t) from this s hs
    intro t ht
    induction t, ht using Set.Finite.induction_on with
    | empty => simp
    | @insert x t _ _ ih =>
      rw [Set.image_insert_eq]
      simpa only [Set.singleton_union] using (hclosed x).union ih
  have hn : genericPt ∉ f '' s := by
    rintro ⟨x,_,hx⟩
    exact hne x hx
  obtain ⟨p,hp⟩ := (denseRange_pointSupport A.variety).exists_mem_open
    (U.isOpen.inter hcl.isOpen_compl) ⟨genericPt,hg,hn⟩
  exact hp.2 ⟨Additive.ofMul p,hp.1,rfl⟩

#print axioms omegaOpenInfiniteN6
end Q484.Unnumbered



