import U13ActualCommonMarks
import U13ActualMarkedPairLog
import U13ShortOpenXY

namespace Q484.Height
open Filter Topology Q484.Signed PowerSeries
open scoped Classical
local instance u13MarkHomPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 7000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

theorem u13_actual_mark_hom (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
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
      let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
      let σ := bernardiSum F
      let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
      let D := fun A => (den A : ℚ_[p.val])
      let t := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
      let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
      let G := H.comap (bernardiActualPoint W p.val)
      let readout := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        let B := bernardiActualPoint W p.val A
        marked A ∧ q A ≠ 0 ∧
        bernardiActualX W p.val B + (W.b₂ : ℚ_[p.val]) / 12 ≠ 0 ∧
        2 * bernardiActualY W p.val B + (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val B +
          (W.a₃ : ℚ_[p.val]) ≠ 0 ∧ U13MarkedAt F (D A) (t A) (q A)
      ∃ (logH : G →+ ℚ_[p.val]) (points : I → G),
        (∀ x : G, logH x = q x.val) ∧
        (∀ i, (points i).val = n • P i) ∧
        (∀ i, readout (n • P i)) ∧
        ∀ i j,
               let A := n • P i
               let B := n • P j
               readout (A+B) ∧ q (A+B) = q A + q B ∧
               logH (points i + points j) = q (A+B) ∧
               let r := D (A+B) * σ (q A) * σ (q B) / (D A * D B * σ (q A + q B))
               r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1 := by
  letI top : ∀ q, TopologicalSpace (bernardiFibre W q) := rankProjectiveTopology W
  intro l V hV
  obtain ⟨U,oU,zU,pair⟩ := u13_actual_marked_pair_log W p hW d
  obtain ⟨S,oS,zS,xy⟩ := u13_short_open_xy W p hW
  obtain ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,single,sums⟩ :=
    u13_actual_common_marks W p hW d P hi (V ∩ (U ∩ S))
      (inter_mem hV (inter_mem (oU.mem_nhds zU) (oS.mem_nhds zS)))
  refine ⟨bad,H,J,n,good,fun _ h => (sub h).1,opened,inf,fin,idx,ball,prop,hn,independent,?_⟩
  intro marked F σ den D t q G readout
  have inU (x : G) : bernardiActualPoint W p.val x.val ∈ U := (sub (show bernardiActualPoint W p.val x.val ∈ H from x.property)).2.1
  have add (x y : G) : q (x+y).val = q x.val + q y.val :=
    (pair x.val y.val (inU x) (inU y)).1
  let logH : G →+ ℚ_[p.val] :=
    { toFun := fun x => q x.val
      map_zero' := by
        have hz := add 0 0
        rw [zero_add] at hz
        exact add_left_cancel ((add_zero _).trans hz).symm
      map_add' := add }
  let points : I → G := fun i => ⟨n • P i,(single i).2.1⟩
  have read (A : (W.map (Int.castRingHom ℚ)).Point) (ha : marked A)
      (hm : U13MarkedAt F (D A) (t A) (q A)) : readout A := by
    obtain ⟨hx,hy⟩ := xy A ha.1 (sub ha.2.1).2.2
    exact ⟨ha,hm.nq,hx,hy,hm⟩
  refine ⟨logH,points,fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro i
    have m := (pair (n • P i) (n • P i) (inU (points i)) (inU (points i))).2
      (single i).1 (single i).1 (sums i i).1
    exact read _ (single i) m.1
  · intro i j A B
    obtain ⟨eq,marks⟩ := pair A B (inU (points i)) (inU (points j))
    obtain ⟨_,_,hm,ratio⟩ := marks (single i).1 (single j).1 (sums i j).1
    exact ⟨read _ (sums i j) hm,eq,rfl,ratio⟩

#print axioms u13_actual_mark_hom
end Q484.Height
