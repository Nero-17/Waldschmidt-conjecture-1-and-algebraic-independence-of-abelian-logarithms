import U13ActualDenominatorValuation
import U13ActualShiftSigmaStrict
import U13ActualCommonMarks
import Q484Recovery043

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
open scoped Classical
local instance u13ValPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

def U13UnitMarkedValuations (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point) : Prop :=
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
  let σ := bernardiSum F
  let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
  let D := fun A => (den A : ℚ_[p.val])
  let z := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  let valid := fun A => 0 < den A ∧ (bernardiX A).den = den A ^ 2 ∧
    D A ≠ 0 ∧ z A ≠ 0 ∧ σ (z A) ≠ 0 ∧
    (D A).valuation = (z A).valuation ∧ (z A).valuation = (σ (z A)).valuation ∧
    ‖σ (z A) / D A‖ = 1 ∧ (σ (z A) / D A).valuation = 0 ∧
    SeriesValue (z A) (bernardiSeries F) (σ (z A))
  ∃ (H : AddSubgroup (bernardiFibre W p)) (n : ℕ),
    IsOpen (H : Set (bernardiFibre W p)) ∧ (H : Set (bernardiFibre W p)).Infinite ∧
    H.FiniteIndex ∧ 0 < n ∧
    (∀ A, A ≠ 0 → bernardiActualPoint W p.val A ∈ H → valid A) ∧
    (∀ A B, bernardiActualPoint W p.val A ∈ H → bernardiActualPoint W p.val B ∈ H →
      A+B ≠ 0 → bernardiActualPoint W p.val (A+B) ∈ H ∧ valid (A+B)) ∧
    let marked := fun A => A ≠ 0 ∧ bernardiActualPoint W p.val A ∈ H ∧ valid A
    (∀ i, marked (n • P i)) ∧ (∀ i j, marked (n • P i + n • P j))

/- U13Unit (TeX 1571–1604): use the one H and n below for the individual
and pairwise denominator terms in the marked splitting. W,p,hW,R,d,P,hi
must be the original model, place, formal chart and independent family.
The sole additional lemma parameter is the full statement of Recovery043.
The final declaration eliminates it by the original theorem (source
6f618df43d, pending signature). The parent must recheck that import and
reuse these marks when instantiating the actual splitting. -/
theorem u13UnitMarkedValuationsOf043
    (unit043 : ∀ {K : Type} [NormedField K],
      (∀ a b : K, ‖a+b‖ ≤ max ‖a‖ ‖b‖) →
      ∀ (q σ d : K → K) (t : K), t ≠ 0 →
      ‖q t - t‖ < ‖t‖ → ‖σ (q t) - q t‖ < ‖q t‖ →
      (∃ u : K, ‖u‖ = 1 ∧ d t = t * u) →
      ‖d t‖ = ‖t‖ ∧ ‖q t‖ = ‖t‖ ∧ ‖σ (q t)‖ = ‖q t‖ ∧
        d t ≠ 0 ∧ q t ≠ 0 ∧ σ (q t) ≠ 0 ∧ ‖σ (q t) / d t‖ = 1)
    (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0) :
    U13UnitMarkedValuations W p d P := by
  unfold U13UnitMarkedValuations
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
  let σ := bernardiSum F
  let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
  let D := fun A => (den A : ℚ_[p.val])
  let z := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  let valid := fun A => 0 < den A ∧ (bernardiX A).den = den A ^ 2 ∧
    D A ≠ 0 ∧ z A ≠ 0 ∧ σ (z A) ≠ 0 ∧
    (D A).valuation = (z A).valuation ∧ (z A).valuation = (σ (z A)).valuation ∧
    ‖σ (z A) / D A‖ = 1 ∧ (σ (z A) / D A).valuation = 0 ∧
    SeriesValue (z A) (bernardiSeries F) (σ (z A))
  obtain ⟨B,oB,zB,base⟩ := u13_actual_denominator_valuation W p hW
  obtain ⟨V,oV,zV,strict⟩ := u13_actual_shift_sigma_strict W p hW d
  obtain ⟨bad,H,J,n,_,sub,opened,inf,_,idx,_,_,hn,_,single,pair⟩ :=
    u13_actual_common_marks W p hW d P hi (B ∩ V) ((oB.inter oV).mem_nhds ⟨zB,zV⟩)
  have val {a b : ℚ_[p.val]} (ha : a ≠ 0) (hb : b ≠ 0) (eq : ‖a‖ = ‖b‖) :
      a.valuation = b.valuation := by
    have hp : (0 : ℝ) < p.val := by exact_mod_cast p.property.pos
    have hp1 : (p.val : ℝ) ≠ 1 := by exact_mod_cast p.property.ne_one
    rwa [Padic.norm_eq_zpow_neg_valuation ha,Padic.norm_eq_zpow_neg_valuation hb,
      zpow_right_inj₀ hp hp1,neg_inj] at eq
  have point (A : (W.map (Int.castRingHom ℚ)).Point) (ha : A ≠ 0)
      (hA : bernardiActualPoint W p.val A ∈ H) : valid A := by
    obtain ⟨_,_,_,_,_,pos,sq,_,_,u,eq,hu⟩ := base A ha (sub hA).1
    obtain ⟨ht,hq,_,series,hs,_⟩ := strict A ha (sub hA).2
    let t := -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
    obtain ⟨ed,ez,es,nd,nz,ns,un⟩ := unit043 (K := ℚ_[p.val]) Padic.nonarchimedean
      (fun _ => z A) σ (fun _ => D A) t ht hq hs ⟨u,hu,eq⟩
    have vd : (D A).valuation = (z A).valuation := val nd nz (ed.trans ez.symm)
    have vs : (z A).valuation = (σ (z A)).valuation := val nz ns es.symm
    refine ⟨pos,sq,nd,nz,ns,vd,vs,un,?_,series⟩
    rw [div_eq_mul_inv,Padic.valuation_mul ns (inv_ne_zero nd),Padic.valuation_inv,
      vd,vs,add_neg_cancel]
  refine ⟨H,n,opened,inf,idx,hn,point,?_,?_⟩
  · intro A B hA hB hnz
    have mem : bernardiActualPoint W p.val (A+B) ∈ H := by
      rw [map_add]
      exact H.add_mem hA hB
    exact ⟨mem,point _ hnz mem⟩
  · intro marked
    exact ⟨fun i => ⟨(single i).1,(single i).2.1,point _ (single i).1 (single i).2.1⟩,
      fun i j => ⟨(pair i j).1,(pair i j).2.1,point _ (pair i j).1 (pair i j).2.1⟩⟩

theorem u13UnitMarkedValuations (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0) :
    U13UnitMarkedValuations W p d P :=
  u13UnitMarkedValuationsOf043 recovery043_unit W p hW d P hi

#print axioms u13UnitMarkedValuationsOf043
#print axioms u13UnitMarkedValuations
end Q484.Height
