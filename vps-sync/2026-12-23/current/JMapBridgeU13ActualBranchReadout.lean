import U13MarkedPowerReadout

namespace Q484.Height
open Filter Topology Q484.Signed Q484.Mixed PowerSeries NormedSpace Q484.JointCrystal
open scoped Classical
local instance u13BranchPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 9000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 8192

private theorem branchPower (p : ℕ) [Fact p.Prime]
    (b : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (u : ℚ_[p]) (hu : u ≠ 0) (k : ℕ) :
    bernardiUpperLog b (u ^ k) = k • bernardiUpperLog b u := by
  have eq : Units.mk0 (u ^ k) (pow_ne_zero k hu) = (Units.mk0 u hu)^k := by
    apply Units.ext
    simp
  rw [bernardiUpperLog,dite_eq_right (pow_ne_zero k hu),eq,map_pow,toAdd_pow,
    bernardiUpperLog,dite_eq_right hu]

private theorem branchOnUnit (p : ℕ) [Fact p.Prime]
    (g b : ℚ_[p]ˣ →* Multiplicative ℚ_[p]) (hg : NormalizedLog p (RingHom.id ℚ_[p]) g)
    (hb : ∀ᶠ z in 𝓝 (0 : ℚ_[p]), bernardiUpperLog b (NormedSpace.exp z) = z)
    (u : ℚ_[p]) (hu : ‖u‖ = 1) : bernardiUpperLog b u = bernardiUpperLog g u := by
  have hlog : {y | ∀ (v : ℚ_[p]ˣ) (m : ℤ), (v : ℚ_[p]) = (p : ℚ_[p])^m * NormedSpace.exp y →
      g v = Multiplicative.ofAdd y} ∈ 𝓝 (0 : ℚ_[p]) := hg
  have hi : ∀ _ : Unit, IsIntegral ℚ_[p] u := fun _ =>
    isIntegral_algebraMap (R := ℚ_[p]) (A := ℚ_[p]) (x := u)
  have hloc : {z | bernardiUpperLog b (NormedSpace.exp z) = z} ∈ 𝓝 (0 : ℚ_[p]) := hb
  obtain ⟨f,⟨k,hk,step⟩,_⟩ := curveBoxUnitDisk p (fun _ : Unit => u) hi (fun _ => hu)
    (fun _ : Unit => (0 : ℚ_[p])) (Filter.univ_mem) (inter_mem hlog hloc)
  obtain ⟨⟨h₁,h₂⟩,pow⟩ := (step k (dvd_refl k)).2 ()
  have nz : u ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have hp : bernardiUpperLog g (u ^ k) = k • f () := by
    rw [bernardiUpperLog,dite_eq_right (pow_ne_zero k nz)]
    exact congrArg Multiplicative.toAdd
      (h₁ (Units.mk0 (u ^ k) (pow_ne_zero k nz)) 0 (by simpa using pow))
  have he : k • bernardiUpperLog b u = k • bernardiUpperLog g u := by
    rw [← branchPower p b u nz,← branchPower p g u nz,hp,pow]
    exact h₂
  rw [nsmul_eq_mul,nsmul_eq_mul] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hk.ne') he

/- Conditional input for Q484Recovery044, at the actualMarkedTorus and
actualMarkedBranch readout used by U13Split. The chart d, independent P,
normalized g and the local inverse law hb for the second branch are explicit.
At integration specialize them to the original chart, marks and logarithms,
discharge hb from that branch's local inverse, and replace the conditional
call by the signed Recovery044 call. No unit agreement is an input. -/
theorem u13_actual_branch_readout (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    (hW : W.Δ ≠ 0) {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R)
    {I : Type*} [Fintype I] (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (hi : ∀ (a : I → ℤ) (m : ℤ), m ≠ 0 → m • (∑ i, a i • P i) = 0 → a = 0)
    (g : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hg : NormalizedLog p.val (RingHom.id ℚ_[p.val]) g)
    (b : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (hb : ∀ᶠ z in 𝓝 (0 : ℚ_[p.val]), bernardiUpperLog b (NormedSpace.exp z) = z) :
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
        (∀ i j,
          bernardiUpperLog b (r i j) = bernardiUpperLog g (r i j) ∧
          bernardiUpperLog b (Y i j / Hsplit i j) = bernardiUpperLog g (Y i j / Hsplit i j) ∧
          bernardiUpperLog b (Y i j / Hsplit i j) = bernardiUpperLog b (r i j) + T i * Q j ∧
          bernardiUpperLog b (r i j) + T i * Q j = bernardiUpperLog g (r i j) + T i * Q j) ∧
        ∀ U ∈ 𝓝 (0 : ℚ_[p.val]),
          let B := Metric.eball (0 : ℚ_[p.val]) (expSeries ℚ_[p.val] ℚ_[p.val]).radius
          ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ m : ℕ, n₀ ∣ m → 0 < m →
            (∀ i, m • Q i ∈ U ∧ m • T i ∈ U ∧ m • Q i ∈ B ∧ m • T i ∈ B) ∧
            ∀ i j, ∀ w : ℚ_[p.val], w = bernardiUpperLog g (r i j) + T i * Q j ∨
              w = bernardiUpperLog b (r i j) + T i * Q j ∨
              w = bernardiUpperLog b (Y i j / Hsplit i j) →
              m • w ∈ U ∧ m • w ∈ B ∧ NormedSpace.exp (m • w) = (Y i j / Hsplit i j)^m := by
  letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
  intro l V hV
  obtain ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,
      logH,points,hlog,hpoints,read,pairs,powers⟩ :=
    u13_marked_power_readout W p hW d P hi g hg V hV
  refine ⟨bad,H,J,n,good,sub,opened,inf,fin,idx,ball,prop,hn,independent,?_⟩
  intro marked F σ den D param q s R₀ t G readout
  refine ⟨logH,points,hlog,hpoints,read,pairs,?_⟩
  intro Q T r Y Hsplit
  have laws (i j : I) :
      bernardiUpperLog b (r i j) = bernardiUpperLog g (r i j) ∧
      bernardiUpperLog b (Y i j / Hsplit i j) = bernardiUpperLog g (Y i j / Hsplit i j) ∧
      bernardiUpperLog b (Y i j / Hsplit i j) = bernardiUpperLog b (r i j) + T i * Q j ∧
      bernardiUpperLog b (r i j) + T i * Q j = bernardiUpperLog g (r i j) + T i * Q j := by
    obtain ⟨_,_,_,_,_,hr,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hu,hs⟩ := pairs i j
    have er := branchOnUnit p.val g b hg hb (r i j) hr
    have eu := branchOnUnit p.val g b hg hb (Y i j / Hsplit i j) hu
    refine ⟨er,eu,?_,?_⟩
    · rw [eu,er]
      exact hs
    · rw [er]
  refine ⟨laws,?_⟩
  intro U hU B
  obtain ⟨n₀,hn₀,step⟩ := powers U hU
  refine ⟨n₀,hn₀,?_⟩
  intro m hm hp
  obtain ⟨vec,tor⟩ := step m hm hp
  refine ⟨vec,?_⟩
  intro i j w hw
  have he : w = bernardiUpperLog g (r i j) + T i * Q j := by
    obtain ⟨_,_,split,same⟩ := laws i j
    rcases hw with h | h | h
    · exact h
    · exact h.trans same
    · exact (h.trans split).trans same
  rw [he]
  exact tor i j

#print axioms u13_actual_branch_readout
end Q484.Height
