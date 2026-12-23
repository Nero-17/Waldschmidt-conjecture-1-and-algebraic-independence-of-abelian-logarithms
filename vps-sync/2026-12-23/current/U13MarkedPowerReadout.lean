import U13ActualSplitLog
import U13SplitCommonPower

namespace Q484.Height
open Filter Topology Q484.Signed Q484.Mixed PowerSeries NormedSpace
open scoped Classical
local instance u13ReadoutPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem u13PowerTransport (p : ℕ) [Fact p.Prime]
    (g : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hg : NormalizedLog p (RingHom.id ℚ_[p]) g)
    {I : Type*} [Fintype I] (q t : I → ℚ_[p]) (Y H r : I → I → ℚ_[p])
    (laws : ∀ i j, ‖Y i j / H i j‖ = 1 ∧ bernardiUpperLog g (Y i j / H i j) =
      bernardiUpperLog g (r i j) + t i * q j) :
    ∀ U ∈ 𝓝 (0 : ℚ_[p]),
      let B := Metric.eball (0 : ℚ_[p]) (expSeries ℚ_[p] ℚ_[p]).radius
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m → 0 < m →
        (∀ i, m • q i ∈ U ∧ m • t i ∈ U ∧ m • q i ∈ B ∧ m • t i ∈ B) ∧
        ∀ i j, m • (bernardiUpperLog g (r i j) + t i * q j) ∈ U ∧
          m • (bernardiUpperLog g (r i j) + t i * q j) ∈ B ∧
          NormedSpace.exp (m • (bernardiUpperLog g (r i j) + t i * q j)) = (Y i j / H i j)^m := by
  intro U hU B
  let e := Fintype.equivFin I
  obtain ⟨n₀,hn₀,step⟩ := u13_split_common_power p g hg
    (fun i => q (e.symm i)) (fun i => t (e.symm i))
    (fun i j => Y (e.symm i) (e.symm j)) (fun i j => H (e.symm i) (e.symm j))
    (fun i j => r (e.symm i) (e.symm j))
    (fun i j => (laws (e.symm i) (e.symm j)).1)
    (fun i j => (laws (e.symm i) (e.symm j)).2) U hU
  refine ⟨n₀,hn₀,?_⟩
  intro m hm hp
  obtain ⟨vec,pair⟩ := step m hm hp
  constructor
  · intro i
    simpa only [Equiv.symm_apply_apply] using vec (e i)
  · intro i j
    simpa only [Equiv.symm_apply_apply] using pair (e i) (e j)

theorem u13_marked_power_readout (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0)
    (g : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hg : NormalizedLog p.val (RingHom.id ℚ_[p.val]) g) :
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
      let param := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
      let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
      let s := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        -2 * (bernardiX A + (W.b₂ : ℚ)/12) /
          (2 * bernardiY A + (W.a₁ : ℚ)*bernardiX A + W.a₃)
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let t := fun A => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀ (q A) -
        1 / (s A : ℚ_[p.val])
      let G := H.comap (bernardiActualPoint W p.val)
      let readout := fun A : (W.map (Int.castRingHom ℚ)).Point =>
        let B := bernardiActualPoint W p.val A
        marked A ∧ q A ≠ 0 ∧
        bernardiActualX W p.val B + (W.b₂ : ℚ_[p.val]) / 12 ≠ 0 ∧
        2 * bernardiActualY W p.val B + (W.a₁ : ℚ_[p.val]) * bernardiActualX W p.val B +
          (W.a₃ : ℚ_[p.val]) ≠ 0 ∧ U13MarkedAt F (D A) (param A) (q A)
      ∃ (logH : G →+ ℚ_[p.val]) (points : I → G),
        (∀ x : G, logH x = q x.val) ∧
        (∀ i, (points i).val = n • P i) ∧
        (∀ i, readout (n • P i)) ∧
        (∀ i j,
               let A := n • P i
               let B := n • P j
               readout (A+B) ∧ q (A+B) = q A + q B ∧
               logH (points i + points j) = q (A+B) ∧
               let r := D (A+B) * σ (q A) * σ (q B) / (D A * D B * σ (q A + q B))
               r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1 ∧
               let E := NormedSpace.exp (-t A * q B)
               let Y := (s B : ℚ_[p.val]) * D (A+B) / (D A * D B)
               let Hsplit := (s B : ℚ_[p.val]) * σ (q A + q B) / (σ (q A) * σ (q B)) * E
               (bernardiY A : ℚ_[p.val]) ≠ 0 ∧ (bernardiY B : ℚ_[p.val]) ≠ 0 ∧
               2 * bernardiY A + (W.a₁ : ℚ)*bernardiX A + W.a₃ ≠ 0 ∧
               2 * bernardiY B + (W.a₁ : ℚ)*bernardiX B + W.a₃ ≠ 0 ∧
               (s A : ℚ_[p.val]) ≠ 0 ∧ (s B : ℚ_[p.val]) ≠ 0 ∧
               q A + q B ≠ 0 ∧ σ (q A + q B) ≠ 0 ∧
               -t A * q B ∈ Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius ∧
               bernardiUpperLog g E = -t A * q B ∧
               D A * D B ≠ 0 ∧ σ (q A) * σ (q B) ≠ 0 ∧ D A * D B * σ (q A + q B) ≠ 0 ∧
               Y ≠ 0 ∧ Hsplit ≠ 0 ∧ E ≠ 0 ∧ ‖E‖ = 1 ∧ Y / Hsplit ≠ 0 ∧
               Y / Hsplit * E = r ∧ ‖Y / Hsplit‖ = 1 ∧
               bernardiUpperLog g (Y / Hsplit) = bernardiUpperLog g r + t A * q B) ∧
        let Q := fun i => q (n • P i)
        let T := fun i => t (n • P i)
        let r := fun i j => D (n • P i + n • P j) * σ (Q i) * σ (Q j) /
          (D (n • P i) * D (n • P j) * σ (Q i + Q j))
        let Y := fun i j => (s (n • P j) : ℚ_[p.val]) * D (n • P i + n • P j) /
          (D (n • P i) * D (n • P j))
        let Hsplit := fun i j => (s (n • P j) : ℚ_[p.val]) * σ (Q i + Q j) /
          (σ (Q i) * σ (Q j)) * NormedSpace.exp (-T i * Q j)
        ∀ U ∈ 𝓝 (0 : ℚ_[p.val]),
          let B := Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius
          ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m → 0 < m →
            (∀ i, m • Q i ∈ U ∧ m • T i ∈ U ∧ m • Q i ∈ B ∧ m • T i ∈ B) ∧
            ∀ i j, m • (bernardiUpperLog g (r i j) + T i * Q j) ∈ U ∧
              m • (bernardiUpperLog g (r i j) + T i * Q j) ∈ B ∧
              NormedSpace.exp (m • (bernardiUpperLog g (r i j) + T i * Q j)) =
                (Y i j / Hsplit i j)^m := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  intro l V hV
  obtain ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,
      logH,points,hlog,hpoints,read,pairs⟩ := u13_actual_split_log W p hW d P hi g hg V hV
  refine ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,?_⟩
  intro marked F σ den D param q s R₀ t G readout
  refine ⟨logH,points,hlog,hpoints,read,pairs,?_⟩
  intro Q T r Y Hsplit
  refine u13PowerTransport p.val g hg Q T Y Hsplit r ?_
  intro i j
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,unit,splitLog⟩ := pairs i j
  exact ⟨unit,splitLog⟩

#print axioms u13_marked_power_readout
end Q484.Height
