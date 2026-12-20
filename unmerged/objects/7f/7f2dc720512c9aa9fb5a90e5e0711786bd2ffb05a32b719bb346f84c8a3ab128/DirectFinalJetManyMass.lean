import Q484.SignedFull.DirectFinalJetMatrixBound
import Q484.SignedFull.DirectFinalJetExtraMass
import Q484.SignedFull.DirectFinalJetExtraDegree
namespace Q484.Signed.Direct
open Q484.Smooth Q484.Arch Q484.Crystal Q484.HeightGrid Q484.Mixed Q484.Local Q484.JointCrystal MvPolynomial
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {ι I J₀ C₀ F Y : Type} [Field F] [CharZero F] [Fintype (Col I J₀)] [DecidableEq (Col I J₀)]
    [Fintype ι] [Fintype I] [Fintype J₀] [Fintype C₀] [DecidableEq Y] {n : ℕ}

theorem signedSlot_nodeMass (σ : F →ₐ[ℚ] ℂ) (R : ℕ) (p : MvPolynomial (FinalParam I J₀ C₀) F) :
    nodeMass σ R (rename signedSlot p) = nodeMass σ R p := by
  have hf : Function.Injective (signedSlot : FinalParam I J₀ C₀ → SignedSlot I J₀ C₀) := by
    rintro (a|⟨s,b⟩) (a'|⟨s',b'⟩) <;> simp [signedSlot]
  have hs : (rename signedSlot p).support = p.support.image (Finsupp.mapDomain signedSlot) := by
    ext m
    rw [mem_support_iff,Finset.mem_image]
    constructor
    · intro h
      obtain ⟨k,rfl,_⟩ := coeff_rename_ne_zero _ _ _ h
      rw [coeff_rename_mapDomain _ hf] at h
      exact ⟨k,mem_support_iff.mpr h,rfl⟩
    · rintro ⟨k,hk,rfl⟩
      rw [coeff_rename_mapDomain _ hf]
      exact mem_support_iff.mp hk
  unfold nodeMass
  rw [hs, Finset.sum_image (Finsupp.mapDomain_injective hf).injOn]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coeff_rename_mapDomain _ hf,Finsupp.mapDomain_support_of_injective hf,Finset.prod_image hf.injOn]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.mapDomain_apply_of_injective hf]

theorem finalJetMany_mass (σ : F →ₐ[ℚ] ℂ) (curve : I → C₀) (u₀ : C₀) (n₀ : ℕ)
    (row col : J₀ → I) (χ q₀ : I → MvPolynomial (FinalParam I J₀ C₀) F)
    (label : ι → I ⊕ Fin 2) (e : Fin n ≃ Col I J₀) (c : ι → F)
    (z : Y → ι × Fin 3 → F) (f : MvPolynomial (ι × Fin 3) F)
    (scalar : Y → F) (power : ℕ) (expo : J₀ → ℤ) (tor : Y → J₀ → Fˣ)
    (R shift B J d : ℕ) (H M D X₀ T : ℝ) (hR : 1 ≤ R + 2*shift)
    (hd : f.totalDegree ≤ d) (hχ : ∀ i, (χ i).totalDegree ≤ 1)
    (hq : ∀ i, (q₀ i).totalDegree ≤ 1) (hH : 0 ≤ H) (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hp : nodeMass σ 1 f ≤ H)
    (hmχ : ∀ i, nodeMass σ 1 (χ i) ≤ M) (hmq : ∀ i, nodeMass σ 1 (q₀ i) ≤ M)
    (hc : ∀ i, ‖σ (c i)‖ ≤ D) (hz : ∀ y i, ‖σ (z y i)‖ ≤ (B:ℝ))
    (hx : ∀ y, ‖σ (scalar y)‖ ≤ X₀) (ht : ∀ y, ‖σ (∏ j, (tor y j : F)^expo j)‖ ≤ T)
    (a b : JetIndex n J × Y) :
    let L := R + 2*shift
    let A := (((n:ℝ)+1)*(1+Fintype.card ((ι × Fin 3) ⊕ FinalParam I J₀ C₀) *
        ((6+D)*(2*(1+(n₀:ℝ)+M))) * ((d+J*4:ℕ):ℝ)))^J * H *
        ((max L (max B 1):ℕ):ℝ)^(d+J*4)
    let E := ((J:ℝ)+1)^n * (1+X₀)^power *
      (T * max 1 ((∑ j, |(expo j : ℝ)|)*(2*(1+(n₀:ℝ)+M)))^J) * (L:ℝ)^J
    nodeMass σ R (rename signedSlot (finalJetTranslate shift (productJet J (fun y =>
      jetConvolution (finalJetPolynomial curve u₀ n₀ row col χ q₀ label e c (z y) f)
        (finalJetExtra e (scalar y) power (finalJetTorusPolynomial curve u₀ n₀ row col χ q₀ e expo (tor y)))) a b))) ≤
      ((J:ℝ)+1)^n * A * E := by
  intro L A E
  have hX := (norm_nonneg _).trans (hx a.2)
  have hT := (norm_nonneg _).trans (ht a.2)
  have ha : 0 ≤ A := by unfold A; positivity
  have he : 0 ≤ E := by unfold E; positivity
  rw [signedSlot_nodeMass]
  refine (finalJetTranslate_nodeMass σ R shift _).trans (productJet_nodeMass σ L _ (by positivity) ?_ a b)
  intro y k hk
  refine jetConvolution_nodeMass σ L _ _ (J:=J) (fun t => ?_) ?_ ?_
  · exact (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hk
  · intro i hi
    refine finalJetPolynomialMass σ curve u₀ n₀ row col χ q₀ label e c (z y) f L B J d H
      ((6+D)*(2*(1+(n₀:ℝ)+M))) hd hχ hq (by positivity) ?_
      (finalJetField_mass σ curve u₀ n₀ row col χ q₀ label e c hM hD hmχ hmq hc)
      (hz y) i ((Finset.sum_le_sum fun t _ => hi t).trans hk)
    rw [jetNodeRename σ _ Sum.inl_injective]
    exact hp
  · intro i hi
    have hsum := (Finset.sum_le_sum fun t _ => hi t).trans hk
    refine (nodeMass_scale σ L hR _ (finalJetExtra_degree e (scalar y) power _
      (finalJetTorusPolynomial_degree curve u₀ n₀ row col χ q₀ e expo (tor y) hχ hq) i hsum)).trans ?_
    refine mul_le_mul_of_nonneg_right ((finalJetExtra_torus_mass σ curve u₀ n₀ row col χ q₀ e expo
      hM hmχ hmq (tor y) (scalar y) power i hsum).trans ?_) (by positivity)
    gcongr
    · exact hx y
    · exact ht y

#print axioms finalJetMany_mass
end Q484.Signed.Direct





