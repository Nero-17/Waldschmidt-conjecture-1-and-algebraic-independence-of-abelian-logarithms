import Q484.CrystalFull.TransportIntegralPlace
import Q484.Curve.ComplexPadicDense
namespace Q484.Crystal
open IsLocalRing Q484.CrystalFull

theorem descend72DenseResidue34 {K : Type} [NormedField K] [IsUltrametricDist K]
    {S : Set K} (hd : Dense S) (z : ResidueField (traceTransportBall K)) :
    ∃ y : traceTransportBall K, (y : K) ∈ S ∧ residue _ y = z := by
  obtain ⟨x,rfl⟩ := residue_surjective z
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp (hd (x : K)) 1 zero_lt_one
  rw [dist_eq_norm] at hxy
  have hball : y ∈ traceTransportBall K := by
    change ‖y‖ ≤ 1
    have h := IsUltrametricDist.norm_add_le_max (x : K) (y - (x : K))
    rw [add_comm,sub_add_cancel] at h
    exact h.trans (max_le x.property (by rw [norm_sub_rev]; exact hxy.le))
  let b : traceTransportBall K := ⟨y,hball⟩
  refine ⟨b,hy,?_⟩
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  rw [IsLocalRing.residue_eq_zero_iff]
  intro hu
  exact hxy.ne ((jetModelBall_isUnit_iff (x - b)).mp hu)

theorem descend72CpResidue34 (p : ℕ) [Fact p.Prime]
    (z : ResidueField (traceTransportBall ℂ_[p])) :
    ∃ y : traceTransportBall ℂ_[p], IsAlgebraic ℚ_[p] (y : ℂ_[p]) ∧ residue _ y = z :=
  descend72DenseResidue34 (Q484.Rank.complexPadic_dense p) z

theorem descend72DenseSurj34 {F K : Type} [Field F] [NormedField K] [IsUltrametricDist K]
    (ι : F →+* K) (hd : DenseRange ι) :
    Function.Surjective (ResidueField.map (transportIntegralEmbedding ι)) := by
  intro z
  obtain ⟨y,⟨a,ha⟩,hz⟩ := descend72DenseResidue34 (S := Set.range ι) hd z
  let b : transportIntegralPlace ι := ⟨a,by
    change ι a ∈ traceTransportBall K
    rw [ha]
    exact y.property⟩
  have h : transportIntegralEmbedding ι b = y := Subtype.ext ha
  exact ⟨residue _ b, by rw [ResidueField.map_residue,h,hz]⟩

theorem descend72OriginalSurj34 (F : Type) [Field F] [CharZero F] [IsAlgClosed F]
    (p : ℕ) [Fact p.Prime] [Algebra F ℂ_[p]] :
    Function.Surjective (ResidueField.map (transportIntegralEmbedding (algebraMap F ℂ_[p]))) :=
  descend72DenseSurj34 _ (Q484.Curve.complexPadicDense F p)

#print axioms descend72OriginalSurj34
#print axioms descend72CpResidue34
#print axioms descend72DenseSurj34
end Q484.Crystal
