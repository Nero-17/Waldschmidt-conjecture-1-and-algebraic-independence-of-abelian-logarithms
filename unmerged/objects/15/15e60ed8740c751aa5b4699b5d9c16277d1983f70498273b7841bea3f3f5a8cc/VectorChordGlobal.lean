import Q484.HeightFull.VectorChordVanish
import Q484.HeightFull.VectorChordSym
import Q484.HeightFull.VectorChordOrigin
import Q484.HeightFull.VectorChordNegative
namespace Q484.HeightFull
open Filter Topology
theorem vectorChordGlobal {G : Type*} [AddCommGroup G] (L : PeriodPair)
    (i : ℂ →+ G) (T : G → ℂ) (s r : ℂ → G) (ζ η p : ℂ → ℂ)
    (tn : ∀ x, T (-x) = -T x) (tt : ∀ x c, T (x+i c) = T x+c)
    (os : ∀ z ∉ L.lattice, s (-z) = -s z) (oz : ∀ z ∉ L.lattice, ζ (-z) = -ζ z)
    (ps : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, s (z+a) = s z)
    (pz : ∀ a ∈ L.lattice, ∀ z ∉ L.lattice, ζ (z+a) = ζ z + η a)
    (az : ∀ z ∉ L.lattice, AnalyticAt ℂ ζ z)
    (pole : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ z in 𝓝[≠] (0 : ℂ), g z = ζ z - 1 / p z)
    (tr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), s z = r z + i (1 / p z))
    (reg : ∀ w ∉ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice →
      AnalyticAt ℂ (fun u => T (s u + s w - s (u+w))) z)
    (left : ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (r z+s w-s (z+w))) 0)
    (right : ∀ w ∉ L.lattice, AnalyticAt ℂ (fun z => T (s z+s w-r (z+w))) (-w))
    (z w : ℂ) (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hzw : z+w ∉ L.lattice) :
    T (s z + s w - s (z+w)) + ζ (z+w) - ζ z - ζ w = 0 := by
  refine vectorChordVanish L (vectorChordError T s ζ)
    (vectorChordSym L.lattice.toAddSubgroup T s ζ) (vectorChordOdd L.lattice.toAddSubgroup T s ζ os oz (fun _ _ _ _ _ => tn _)) ?_
    (fun v _ => vectorChordPeriod L.lattice.toAddSubgroup T s ζ η ps pz v) ?_ ?_ z w hz hw hzw
  · intro v hv u hu huv
    have h : AnalyticAt ℂ (fun t : ℂ => t+v) u := analyticAt_id.add analyticAt_const
    exact ((((reg v hv u hu huv).add ((show AnalyticAt ℂ ζ ((fun t : ℂ => t+v) u) from az _ huv).comp (f := fun t : ℂ => t+v) h)).sub (az u hu)).sub
      (show AnalyticAt ℂ (fun _ => ζ v) u from analyticAt_const)).differentiableAt
  · intro v hv
    have h : AnalyticAt ℂ (fun t : ℂ => t+v) 0 := analyticAt_id.add analyticAt_const
    have a : AnalyticAt ℂ ζ ((fun t : ℂ => t+v) 0) := by simpa using az v hv
    exact vectorChordOrigin i T s r p ζ v tr (Eventually.of_forall fun _ => tt _ _) pole
      (a.comp (f := fun t : ℂ => t+v) h) (left v hv)
  · intro v hv
    have ht : Tendsto (fun z : ℂ => z+v) (𝓝[≠] (-v)) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa only [id_eq,neg_add_cancel] using (continuousAt_id.add_const v :
          ContinuousAt (fun t : ℂ => t+v) (-v)).tendsto.mono_left (nhdsWithin_le_nhds (s := {(-v)}ᶜ))
      · filter_upwards [self_mem_nhdsWithin] with t h
        exact fun e => h (eq_neg_of_add_eq_zero_left e)
    exact vectorChordNegative s r i T p ζ v (ht.eventually tr)
      (Eventually.of_forall fun _ => tt _) pole (az _ (by simpa using hv)) (right v hv)
#print axioms vectorChordGlobal
end Q484.HeightFull




