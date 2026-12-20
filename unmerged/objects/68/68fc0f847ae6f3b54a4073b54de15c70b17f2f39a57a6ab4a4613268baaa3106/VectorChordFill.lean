import Q484.HeightFull.VectorFill
namespace Q484.HeightFull
open Filter
open scoped Topology Classical PeriodPair

theorem vectorChordFill (L : PeriodPair) (w : ℂ) (hw : w ∉ L.lattice) (f g h : ℂ → ℂ)
    (hd : ∀ z ∉ L.lattice, z+w ∉ L.lattice → DifferentiableAt ℂ f z)
    (hp : ∀ u ∈ L.lattice, ∀ z ∉ L.lattice, z+w ∉ L.lattice → f (z+u) = f z)
    (hg : DifferentiableAt ℂ g 0) (eg : f =ᶠ[𝓝[≠] 0] g)
    (hh : DifferentiableAt ℂ h (-w)) (eh : f =ᶠ[𝓝[≠] (-w)] h) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ u ∈ L.lattice, ∀ z, F (z+u) = F z) ∧
        ∀ z ∉ L.lattice, z+w ∉ L.lattice → F z = f z := by
  let a := fun z => if z+w ∈ L.lattice then h (-w) else f z
  have pa : ∀ u ∈ L.lattice, ∀ z ∉ L.lattice, a (z+u) = a z := by
    intro u hu z hz
    by_cases ha : z+w ∈ L.lattice
    · have ht : z+u+w ∈ L.lattice := by rw [add_right_comm]; exact L.lattice.add_mem ha hu
      simp [a,ha,ht]
    · have ht : z+u+w ∉ L.lattice := by
        rw [add_right_comm]
        exact fun h => ha (by simpa using L.lattice.sub_mem h hu)
      simp [a,ha,ht,hp u hu z hz ha]
  have near (z : ℂ) (hz : z+w ∉ L.lattice) : a =ᶠ[𝓝 z] f := by
    have ht : ContinuousAt (fun t => t+w) z := continuousAt_id.add_const w
    filter_upwards [ht (L.isClosed_lattice.isOpen_compl.mem_nhds hz)] with t ht'
    exact if_neg ht'
  have dw : DifferentiableAt ℂ a (-w) := by
    apply hh.congr_of_eventuallyEq
    rw [eventuallyEq_nhdsWithin_iff] at eh
    have ht : ContinuousAt (fun t => t+w) (-w) := continuousAt_id.add_const w
    filter_upwards [eh,ht (by simpa using L.compl_lattice_sdiff_singleton_mem_nhds 0 :
      ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (-w+w))] with t he ht'
    by_cases e : t = -w
    · simp [a,e]
    · have hn : t+w ∉ L.lattice := fun b => ht' ⟨b,fun h => e (eq_neg_of_add_eq_zero_left h)⟩
      exact (if_neg hn).trans (he e)
  have da : ∀ z ∉ L.lattice, DifferentiableAt ℂ a z := by
    intro z hz
    by_cases e : z+w ∈ L.lattice
    · have he : DifferentiableAt ℂ a (z-(z+w)) := by simpa using dw
      apply (he.comp (f := fun t : ℂ => t-(z+w)) z (differentiableAt_id.sub_const _)).congr_of_eventuallyEq
      filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with t ht
      have hn : t-(z+w) ∉ L.lattice := fun b => ht (by simpa using L.lattice.add_mem b e)
      simpa [Function.comp_def] using pa _ e _ hn
    · exact (hd z hz e).congr_of_eventuallyEq (near _ e)
  obtain ⟨F,d,p,b⟩ := vectorFill L a g da pa hg
    (((near 0 (by simpa using hw)).filter_mono nhdsWithin_le_nhds).trans eg)
  exact ⟨F,d,p,fun z hz ha => (b z hz).trans (if_neg ha)⟩

#print axioms vectorChordFill
end Q484.HeightFull
