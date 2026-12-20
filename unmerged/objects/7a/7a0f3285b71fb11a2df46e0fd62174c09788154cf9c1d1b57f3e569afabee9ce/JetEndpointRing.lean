import Mathlib

namespace Q484.CrystalFull
open PowerSeries
noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K] (u : K)

def jetEndpointTerm (f : PowerSeries K) (n : ℕ) := coeff n f * u ^ n

theorem jetEndpoint_mul {f g : PowerSeries K}
    (hf : Summable (jetEndpointTerm u f)) (hg : Summable (jetEndpointTerm u g)) :
    HasSum (jetEndpointTerm u (f*g))
      ((∑' n, jetEndpointTerm u f n) * ∑' n, jetEndpointTerm u g n) := by
  have : NonarchimedeanRing K :=
    { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }
  have hfg := hf.mul_of_nonarchimedean hg
  rw [hf.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg hfg]
  convert (summable_sum_mul_antidiagonal_of_summable_mul hfg).hasSum using 1
  funext n
  unfold jetEndpointTerm
  rw [coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  have h : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← h, pow_add]
  ring

omit [IsUltrametricDist K] in
theorem jetEndpoint_one : HasSum (jetEndpointTerm u 1) 1 := by
  have h : jetEndpointTerm u 1 0 = 1 := by simp [jetEndpointTerm]
  exact h ▸ (hasSum_single (f := jetEndpointTerm u 1) 0
    (fun n hn => by simp [jetEndpointTerm, coeff_one, hn]))

def jetConvergent : Subring (PowerSeries K) where
  carrier := {f | Summable (jetEndpointTerm u f)}
  one_mem' := (jetEndpoint_one u).summable
  zero_mem' := by
    change Summable (jetEndpointTerm u 0)
    simpa [jetEndpointTerm] using (summable_zero : Summable (fun _ : ℕ => (0 : K)))
  add_mem' := by
    intro f g (hf : Summable (jetEndpointTerm u f)) (hg : Summable (jetEndpointTerm u g))
    change Summable (jetEndpointTerm u (f+g))
    simpa only [jetEndpointTerm, map_add, add_mul] using hf.add hg
  neg_mem' := by
    intro f (hf : Summable (jetEndpointTerm u f))
    change Summable (jetEndpointTerm u (-f))
    simpa only [jetEndpointTerm, map_neg, neg_mul] using hf.neg
  mul_mem' := fun {f g} hf hg => (jetEndpoint_mul u (f := f) (g := g) hf hg).summable

theorem mem_jetConvergent (f : PowerSeries K) :
    f ∈ jetConvergent u ↔ Summable (fun n => coeff n f * u^n) := Iff.rfl

def jetAt : jetConvergent u →+* K where
  toFun f := ∑' n, jetEndpointTerm u f.val n
  map_one' := (jetEndpoint_one u).tsum_eq
  map_zero' := by change (∑' n, jetEndpointTerm u 0 n) = 0; simp [jetEndpointTerm]
  map_mul' f g := (jetEndpoint_mul u (f := f.val) (g := g.val) f.property g.property).tsum_eq
  map_add' f g := by
    have hf : Summable (jetEndpointTerm u f.val) := f.property
    have hg : Summable (jetEndpointTerm u g.val) := g.property
    change (∑' n, jetEndpointTerm u (f.val + g.val) n) = _
    simpa only [jetEndpointTerm, map_add, add_mul] using (hf.hasSum.add hg.hasSum).tsum_eq

theorem jetAt_apply (f : jetConvergent u) :
    jetAt u f = ∑' n, coeff n f.val * u ^ n := rfl

theorem jetAt_C (a : K) :
    ∃ f : jetConvergent u, f.val = PowerSeries.C a ∧ jetAt u f = a := by
  have h : jetEndpointTerm u (PowerSeries.C a) 0 = a := by simp [jetEndpointTerm]
  have hs : HasSum (jetEndpointTerm u (PowerSeries.C a)) a := by
    simpa only [h] using (hasSum_single (f := jetEndpointTerm u (PowerSeries.C a)) 0
      (fun n hn => by simp [jetEndpointTerm, PowerSeries.coeff_C, hn]))
  exact ⟨⟨PowerSeries.C a, hs.summable⟩, rfl, hs.tsum_eq⟩

end
end Q484.CrystalFull
