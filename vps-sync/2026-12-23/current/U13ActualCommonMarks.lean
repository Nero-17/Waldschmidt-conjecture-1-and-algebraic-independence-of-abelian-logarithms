import U13ActualLogOpenSubgroup
import U13ActualOpenPole
import U13SecantFiniteIndex
import JMapHeightU13Independent
import Q484.Height.BernardiBad
import Q484.Signed.CommonMultiple

namespace Q484.Height
open Filter Topology Q484.Signed
open scoped Classical
local instance u13MarksPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

def U13MarkPole (W : WeierstrassCurve.Affine ℤ) (q : Nat.Primes)
    (A : (W.map (Int.castRingHom ℚ)).Point) : Prop :=
  bernardiY A ≠ 0 ∧
  ‖(bernardiX A : ℚ_[q.val]) / (bernardiY A : ℚ_[q.val])‖ < 1 ∧
  ‖(bernardiY A : ℚ_[q.val])⁻¹‖ < 1 ∧
  bernardiVal q.val (bernardiX A) < 0 ∧ q.val ∣ (bernardiX A).den

private theorem u13_mark_pole_group (W : WeierstrassCurve.Affine ℤ) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) (q : Nat.Primes) :
    letI := rankProjectiveTopology W q
    ∃ J : AddSubgroup (bernardiFibre W q),
      IsOpen (J : Set (bernardiFibre W q)) ∧ (J : Set (bernardiFibre W q)).Infinite ∧
      Finite (bernardiFibre W q ⧸ J) ∧ J.FiniteIndex ∧
      ∀ A, A ≠ 0 → bernardiActualPoint W q.val A ∈ J → U13MarkPole W q A := by
  letI := rankProjectiveTopology W q
  obtain ⟨O,op,h0,pole⟩ := u13_actual_open_pole W q hW
  obtain ⟨J,sub,opened,inf,_⟩ := u13_actual_log_open_subgroup W q hW d O (op.mem_nhds h0)
  obtain ⟨_,fin,idx⟩ := u13_secant_finite_index W q hW J opened inf
  exact ⟨J,opened,inf,fin,idx,fun A ha hA => pole A ha (sub hA)⟩

theorem u13_actual_common_marks (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0) :
    letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
    let l := bernardiActualLog W p.val d
    ∀ V ∈ 𝓝 (0 : bernardiFibre W p),
    ∃ (bad : Finset Nat.Primes) (H : AddSubgroup (bernardiFibre W p))
      (J : ∀ q : ↥bad, AddSubgroup (bernardiFibre W q.val)) (n : ℕ),
      (∀ q : Nat.Primes, q ∉ bad → (W.map (Int.castRingHom (ZMod q.val))).IsElliptic) ∧
      (H : Set (bernardiFibre W p)) ⊆ V ∧ IsOpen (H : Set (bernardiFibre W p)) ∧
      (H : Set (bernardiFibre W p)).Infinite ∧ Finite (bernardiFibre W p ⧸ H) ∧ H.FiniteIndex ∧
      (∃ (e : ℚ_[p.val] → bernardiFibre W p) (r : ℝ), 0 < r ∧
        (H : Set (bernardiFibre W p)) = e '' Metric.ball 0 r ∧
        l '' (H : Set (bernardiFibre W p)) = Metric.ball 0 r ∧
        (∀ x ∈ H, ∀ y ∈ H, l (x+y) = l x + l y) ∧
        (∀ x ∈ H, e (l x) = x) ∧ (∀ z ∈ Metric.ball 0 r, l (e z) = z)) ∧
      (∀ q : ↥bad, IsOpen (J q : Set (bernardiFibre W q.val)) ∧
        (J q : Set (bernardiFibre W q.val)).Infinite ∧
        Finite (bernardiFibre W q.val ⧸ J q) ∧ (J q).FiniteIndex ∧
        ∀ A, A ≠ 0 → bernardiActualPoint W q.val.val A ∈ J q → U13MarkPole W q.val A) ∧
      0 < n ∧
      (∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • (n • P i)) = 0 → a = 0) ∧
      let marked := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        A ≠ 0 ∧ bernardiActualPoint W p.val A ∈ H ∧
        ∀ q : ↥bad, bernardiActualPoint W q.val.val A ∈ J q ∧ U13MarkPole W q.val A
      (∀ i, marked (n • P i)) ∧ (∀ i j, marked (n • P i + n • P j)) := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  intro l V hV
  obtain ⟨bad,good⟩ := bernardi_bad W hW
  obtain ⟨H,sub,opened,inf,ball⟩ := u13_actual_log_open_subgroup W p hW d V hV
  obtain ⟨_,fin,idx⟩ := u13_secant_finite_index W p hW H opened inf
  choose J prop using fun q : ↥bad => u13_mark_pole_group W hW d q.val
  let place : Option (↥bad) → Nat.Primes
    | none => p
    | some q => q.val
  let groups : ∀ i, AddSubgroup (bernardiFibre W (place i))
    | none => H
    | some q => J q
  letI finite : ∀ i, Finite (bernardiFibre W (place i) ⧸ groups i) := by
    rintro (_|q)
    · exact fin
    · exact (prop q).2.2.1
  obtain ⟨n,hn,all⟩ := common_local_multiple (A := fun i => bernardiFibre W (place i)) groups
  obtain ⟨independent,nz,sums⟩ := u13_independent P n hn hi
  have here (i : I) : bernardiActualPoint W p.val (n • P i) ∈ H := by
    rw [map_nsmul]
    exact all none (bernardiActualPoint W p.val (P i))
  have there (q : ↥bad) (i : I) : bernardiActualPoint W q.val.val (n • P i) ∈ J q := by
    rw [map_nsmul]
    exact all (some q) (bernardiActualPoint W q.val.val (P i))
  refine ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,?_⟩
  intro marked
  constructor
  · intro i
    exact ⟨nz i,here i,fun q => ⟨there q i,(prop q).2.2.2.2 _ (nz i) (there q i)⟩⟩
  · intro i j
    refine ⟨sums i j,?_,?_⟩
    · rw [map_add]
      exact H.add_mem (here i) (here j)
    · intro q
      have mem : bernardiActualPoint W q.val.val (n • P i + n • P j) ∈ J q := by
        rw [map_add]
        exact (J q).add_mem (there q i) (there q j)
      exact ⟨mem,(prop q).2.2.2.2 _ (sums i j) mem⟩

#print axioms u13_actual_common_marks
end Q484.Height
