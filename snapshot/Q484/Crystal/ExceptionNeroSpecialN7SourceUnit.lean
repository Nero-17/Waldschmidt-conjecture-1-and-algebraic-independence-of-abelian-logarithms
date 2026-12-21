import Mathlib
namespace Q484.Crystal.NeroFirstCopy
theorem specialN7SourceUnit {ι O M K : Type*} [CommRing O] [Field M] [Field K]
    (f : O →+* M) (hf : Function.Injective f) (v : O →+* K)
    (a b : ι → O) (ha : ∃ p, IsUnit (a p)) (hb : ∃ q, IsUnit (b q))
    (cross : ∀ i j, f (a i) * f (b j) = f (a j) * f (b i)) :
    ∃! u : Oˣ, (∀ i, b i = (u : O) * a i) ∧
      ∀ i, v (b i) = (↑(Units.map v.toMonoidHom u) : K) * v (a i) := by
  obtain ⟨p,hp⟩ := ha
  obtain ⟨q,hq⟩ := hb
  have eq (i j : ι) : a i * b j = a j * b i := by
    apply hf
    simpa only [map_mul] using cross i j
  let c := b p * (↑(hp.unit⁻¹) : O)
  have hc (i : ι) : b i = c * a i := by
    calc
      b i = (↑(hp.unit⁻¹) : O) * (a p * b i) := by
        have hu : (↑(hp.unit⁻¹) : O) * a p = 1 := hp.unit.inv_val
        rw [← mul_assoc, hu, one_mul]
      _ = c * a i := by rw [eq p i]; unfold c; ring
  have hu : IsUnit c := by
    have h : c * (a q * (↑(hq.unit⁻¹) : O)) = 1 := by
      rw [← mul_assoc, ← hc q]
      exact hq.unit.val_inv
    exact ⟨⟨c,_,h,(mul_comm _ _).trans h⟩,rfl⟩
  refine ⟨hu.unit, ⟨?_, ?_⟩, ?_⟩
  · intro i
    rw [hu.unit_spec, hc i]
  · intro i
    change v (b i) = v (↑hu.unit) * v (a i)
    rw [hu.unit_spec, hc i, map_mul]
  · intro u h
    apply Units.ext
    have e : (u : O) * a p = (↑hu.unit : O) * a p := by
      rw [← h.1 p, hu.unit_spec, hc p]
    have e' := congrArg (fun z : O => z * (↑(hp.unit⁻¹) : O)) e
    have hu' : a p * (↑(hp.unit⁻¹) : O) = 1 := hp.unit.val_inv
    simpa only [mul_assoc, hu', mul_one] using e'

#print axioms specialN7SourceUnit
end Q484.Crystal.NeroFirstCopy
