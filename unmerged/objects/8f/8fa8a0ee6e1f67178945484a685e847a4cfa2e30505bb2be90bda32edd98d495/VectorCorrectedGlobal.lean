import Q484.HeightFull.VectorChordGlobal
namespace Q484.HeightFull
open Filter Topology
theorem vectorCorrectedGlobal {G : Type*} [AddCommGroup G] (L : PeriodPair)
    (i : ℂ →+ G) (T : G → ℂ) (s r : ℂ → G) (ζ η p g : ℂ → ℂ)
    (tn : ∀ x, T (-x) = -T x) (tt : ∀ x c, T (x+i c) = T x+c)
    (os : ∀ z ∉ L.lattice, s (-z) = -s z) (oz : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (ps : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, s (z+a) = s z)
    (pz : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+a) = ζ z + η a)
    (az : ∀ z ∉ L.lattice, AnalyticAt ℂ ζ z)
    (pole : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = ζ z - 1 / p z)
    (ag : AnalyticAt ℂ g 0)
    (tr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s z - r z = i (g z + 1 / p z))
    (reg : ∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
      AnalyticAt ℂ (fun u => T (s u + s w - s (u+w))) z)
    (left : ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (r z+s w-s (z+w))) 0)
    (right : ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (s z+s w-r (z+w))) (-w))
    (z w : ℂ) (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z+w ∉ L.lattice) :
    T (s z + s w - s (z+w)) + ζ (z+w) - ζ z - ζ w = 0 := by
  refine vectorChordGlobal L i T s (fun x => r x + i (g x)) ζ η p tn tt os oz ps pz az pole
    ?_ reg ?_ ?_ z w hz hw hzw
  · filter_upwards [tr] with x hx
    rw [map_add,sub_eq_iff_eq_add] at hx
    rw [hx]
    abel
  · intro v hv
    apply ((left v hv).add ag).congr
    exact Eventually.of_forall fun x => by
      simp only [Pi.add_apply]
      rw [← tt,show r x+i (g x)+s v-s (x+v) = r x+s v-s (x+v)+i (g x) by abel]
  · intro v hv
    have a : AnalyticAt ℂ (fun x : ℂ => x+v) (-v) := analyticAt_id.add analyticAt_const
    have b : AnalyticAt ℂ g (-v+v) := by simpa using ag
    apply ((right v hv).add (b.comp (f := fun x : ℂ => x+v) a).neg).congr
    exact Eventually.of_forall fun x => by
      simp only [Pi.add_apply,Pi.neg_apply,Function.comp_apply]
      rw [← tt,map_neg,show s x+s v-(r (x+v)+i (g (x+v))) = s x+s v-r (x+v)+ -i (g (x+v)) by abel]
#print axioms vectorCorrectedGlobal
end Q484.HeightFull
