import Q484.Katz.Entry77Transport
namespace Q484.Katz
open Q484.CrystalFull PowerSeries
variable {σ K : Type} [NormedField K] [IsUltrametricDist K] [Fintype σ]

theorem flexPolynomialConverges (u : K) (a v : σ → K) (p : MvPolynomial σ K) :
    MvPolynomial.aeval (jetShiftLine a v) p ∈ jetConvergent u := by
  have hx : HasSum (jetEndpointTerm u X) u := by
    have h : jetEndpointTerm u X 1 = u := by simp [jetEndpointTerm]
    simpa only [h] using (hasSum_single (f := jetEndpointTerm u X) 1
      (fun n hn => by simp [jetEndpointTerm,coeff_X,hn,Ne.symm hn]))
  have hc (b : K) : C b ∈ jetConvergent u := by
    obtain ⟨y,hy,_⟩ := jetAt_C u b
    rw [← hy]
    exact y.property
  induction p using MvPolynomial.induction_on with
  | C b =>
    rw [MvPolynomial.aeval_C]
    exact hc b
  | add p q hp hq =>
    rw [map_add]
    exact (jetConvergent u).add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul,MvPolynomial.aeval_X]
    exact (jetConvergent u).mul_mem hp ((jetConvergent u).add_mem (hc (a i))
      ((jetConvergent u).mul_mem (hc (v i)) hx.summable))

end Q484.Katz
