import Q484.HeightFull.VectorChordKernel
import Q484.Geometry.AmbientKernel
import Q484.HeightFull.VectorChordGlobal
import Q484.HeightFull.VectorZetaPole

namespace Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj
open Q484.Geometry CategoryTheory AlgebraicGeometry Q484.HeightGrid

theorem vectorChordReadback {A G : Type} [AddCommGroup A] [AddCommGroup G]
    (u : ℂ →+ A) (s : A → G) (i : ℂ →+ G) (π : G →+ A) (T : G → ℂ)
    (proj : ∀ a, π (s a) = a) (read : ∀ x, π x = 0 → i (T x) = x)
    (z w : ℂ) :
    i (T (s (u z) + s (u w) - s (u (z+w)))) = s (u z) + s (u w) - s (u (z+w)) := by
  apply read
  rw [map_sub,map_add,proj,proj,proj,map_add,sub_self]

theorem vectorChordProjection {K : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} (E : VectorExtension A) (deg : E.degree = 1) :
    ∃ i : ℂ →+ E.ambientPoints ℂ, Function.Injective i ∧
      (∀ c, E.project _ (i c) = 0) ∧
      (∀ x : E.ambientPoints ℂ, E.project _ x = 0 → ∃ c, i c = x) ∧
      ∀ c, i c = E.ambientKernel ℂ (fun _ => c) := by
  let j : Fin E.degree := ⟨0,by rw [deg]; decide⟩
  let i : ℂ →+ E.ambientPoints ℂ := (E.ambientKernel ℂ).comp
    { toFun := fun c _ => c
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨i,?_,?_,?_,fun _ => rfl⟩
  · intro a b h
    have h' := congrFun (E.faithful (Over.mk (fieldSpecMap K ℂ)) h) j
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of ℂ)).inv).1 h'
  · intro c
    apply (E.exactness _ (i c)).mpr
    exact ⟨fun _ => (Scheme.ΓSpecIso (.of ℂ)).inv c,rfl⟩
  · intro x hx
    obtain ⟨v,rfl⟩ := E.project_ker_le_ambientKernel ℂ (show x ∈ (E.project _).ker from hx)
    refine ⟨v j, congrArg (E.ambientKernel ℂ) (funext fun k => congrArg v ?_)⟩
    apply Fin.ext
    have h := k.isLt
    change 0 = k.val
    omega

#print axioms vectorChordProjection
#print axioms vectorChordReadback
open Q484.HeightFull Filter Topology

theorem vectorChordActual {A G : Type} [AddCommGroup A] [AddCommGroup G]
    {S X Y ζ g : ℂ → ℂ} {periods quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S periods quasi) (d : SlopeDisc S g X Y ζ ⊤)
    (L : PeriodPair) (u : ℂ →+ A) (zeroes : ∀ z, S z = 0 ↔ u z = 0)
    (lat : ∀ z, u z = 0 ↔ z ∈ L.lattice)
    (s : A → G) (i : ℂ →+ G) (π : G →+ A) (hi : Function.Injective i)
    (vert : ∀ c, π (i c) = 0) (proj : ∀ a, π (s a) = a)
    (kernel : ∀ x, π x = 0 → ∃ c, i c = x)
    (r : ℂ → G) (e : ℂ → ℂ)
    (os : ∀ z ∉ L.lattice, s (u (-z)) = -s (u z))
    (oz : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (pz : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+a) = ζ z + e a)
    (az : ∀ z ∉ L.lattice, AnalyticAt ℂ ζ z)
    (tr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s (u z) = r z + i (1 / (-2*X z/Y z)))
    (regular : ∀ T : G → ℂ, (∀ x, π x = 0 → i (T x) = x) →
      (∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
        AnalyticAt ℂ (fun a => T (s (u a) + s (u w) - s (u (a+w)))) z) ∧
      (∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (r z+s (u w)-s (u (z+w)))) 0) ∧
      ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (s (u z)+s (u w)-r (z+w))) (-w)) :
    ∀ z w, u z ≠ 0 → u w ≠ 0 → u (z+w) ≠ 0 →
      s (u z) + s (u w) = s (u (z+w)) - i (coverSlope X Y z w) := by
  obtain ⟨T,read,tn,tt⟩ := vectorChordKernel s i π hi vert proj kernel
  obtain ⟨reg,left,right⟩ := regular T read
  refine vectorChordIdentity h d u zeroes s i T
    (fun z w _ _ _ => vectorChordReadback u s i π T proj read z w) ?_
  intro z w hz hw ha
  refine vectorChordGlobal L i T (fun a => s (u a)) r ζ e (fun a => -2*X a/Y a)
    tn tt os oz ?_ pz az (vectorZetaPole d h.simple) tr reg left right z w
      (mt (lat z).mpr hz) (mt (lat w).mpr hw) (mt (lat _).mpr ha)
  intro a ha b _
  rw [map_add,(lat a).mpr ha,add_zero]

#print axioms vectorChordActual
end Q484.Height.MarkedProjection



