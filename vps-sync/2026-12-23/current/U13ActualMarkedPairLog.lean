import U13ActualMarkedUnit
import Q484.Unnumbered20.ShortZero

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
local instance u13PairPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

private theorem markedPairShrink {G K : Type} [AddZeroClass G] [TopologicalSpace G]
    [Add K] (l : G → K) (U : Set G) (oU : IsOpen U) (zU : 0 ∈ U)
    (cont : ContinuousAt (fun z : G × G => z.1 + z.2) 0)
    (law : ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2) :
    ∃ V : Set G, IsOpen V ∧ 0 ∈ V ∧ V ⊆ U ∧
      ∀ x ∈ V, ∀ y ∈ V, x+y ∈ U ∧ l (x+y) = l x + l y := by
  have add : Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    change Tendsto (fun z : G × G => z.1 + z.2) (𝓝 0) (𝓝 ((0 : G)+0)) at cont
    rwa [zero_add] at cont
  have h : {z : G × G | z.1 + z.2 ∈ U ∧ l (z.1+z.2) = l z.1 + l z.2} ∈
      𝓝 ((0 : G),(0 : G)) := (add.eventually (oU.eventually_mem zU)).and law
  rw [nhds_prod_eq] at h
  obtain ⟨A,hA,B,hB,sub⟩ := Filter.mem_prod_iff.mp h
  obtain ⟨V,hV,oV,zV⟩ := mem_nhds_iff.mp (inter_mem (oU.mem_nhds zU) (inter_mem hA hB))
  exact ⟨V,oV,zV,fun _ h => (hV h).1,fun x hx y hy =>
    @sub (x,y) ⟨(hV hx).2.1,(hV hy).2.2⟩⟩

private theorem markedPairPull {A G K : Type} [AddZeroClass A] [AddZeroClass G]
    [TopologicalSpace G] [Add K] (e : A →+ G) (l : G → K)
    (mark : A → Prop) (unit : A → A → K → Prop)
    (pre₁ pre₂ pre₃ : A → Prop)
    (marked : ∃ U : Set G, IsOpen U ∧ 0 ∈ U ∧
      (∀ x, x ≠ 0 → e x ∈ U → pre₁ x ∧ pre₂ x ∧ pre₃ x ∧ mark x) ∧
      ∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 →
        e x ∈ U → e y ∈ U → e (x+y) ∈ U → unit x y (l (e (x+y))))
    (localLaw : ContinuousAt (fun z : G × G => z.1 + z.2) 0 ∧
      ∀ᶠ z : G × G in 𝓝 0, l (z.1 + z.2) = l z.1 + l z.2) :
    ∃ V : Set G, IsOpen V ∧ 0 ∈ V ∧
      ∀ x y : A, e x ∈ V → e y ∈ V →
        l (e (x+y)) = l (e x) + l (e y) ∧
        (x ≠ 0 → y ≠ 0 → x+y ≠ 0 →
          mark x ∧ mark y ∧ mark (x+y) ∧ unit x y (l (e x) + l (e y))) := by
  obtain ⟨U,oU,zU,point,ratio⟩ := marked
  obtain ⟨V,oV,zV,sub,pair⟩ := markedPairShrink l U oU zU localLaw.1 localLaw.2
  refine ⟨V,oV,zV,?_⟩
  intro x y hx hy
  have both := pair (e x) hx (e y) hy
  have sum : e (x+y) ∈ U := by
    rw [map_add]
    exact both.1
  have eq := (congrArg l (map_add e x y)).trans both.2
  refine ⟨eq,?_⟩
  intro nx ny ns
  exact ⟨(point x nx (sub hx)).2.2.2, (point y ny (sub hy)).2.2.2,
    (point (x+y) ns sum).2.2.2,
    Eq.mp (congrArg (unit x y) eq) (ratio x y nx ny ns (sub hx) (sub hy) sum)⟩

theorem u13_actual_marked_pair_log (W : WeierstrassCurve.Affine ℤ)
    (p : Nat.Primes) (hW : W.Δ ≠ 0)
    {R : PowerSeries ℚ} (d : SigmaFormalChart (bernardiCurve W) R) :
    letI top : ∀ w, TopologicalSpace (bernardiFibre W w) := rankProjectiveTopology W
    let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
    let σ := bernardiSum F
    let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
    let D := fun A => (den A : ℚ_[p.val])
    let t := fun A : (W.map (Int.castRingHom ℚ)).Point =>
      -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
    let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
    ∃ V : Set (bernardiFibre W p), IsOpen V ∧ 0 ∈ V ∧
      ∀ P Q : (W.map (Int.castRingHom ℚ)).Point,
        bernardiActualPoint W p.val P ∈ V →
        bernardiActualPoint W p.val Q ∈ V →
        q (P+Q) = q P + q Q ∧
        (P ≠ 0 → Q ≠ 0 → P+Q ≠ 0 →
          U13MarkedAt F (D P) (t P) (q P) ∧
          U13MarkedAt F (D Q) (t Q) (q Q) ∧
          U13MarkedAt F (D (P+Q)) (t (P+Q)) (q (P+Q)) ∧
          let r := D (P+Q) * σ (q P) * σ (q Q) / (D P * D Q * σ (q P + q Q))
          r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1) := by
  classical
  letI : AddZeroClass (bernardiFibre W p) :=
    inferInstanceAs (AddZeroClass (W.map (Int.castRingHom ℚ_[p.val])).Point)
  letI : TopologicalSpace (bernardiFibre W p) := rankProjectiveTopology W p
  let F := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R + C ((W.b₂ : ℚ_[p.val]) / 12)
  let σ := bernardiSum F
  let den := fun A : (W.map (Int.castRingHom ℚ)).Point => Nat.sqrt (bernardiX A).den
  let D := fun A => (den A : ℚ_[p.val])
  let t := fun A : (W.map (Int.castRingHom ℚ)).Point =>
    -(bernardiX A : ℚ_[p.val]) / (bernardiY A : ℚ_[p.val])
  let q := fun A => bernardiActualLog W p.val d (bernardiActualPoint W p.val A)
  exact markedPairPull (A := (W.map (Int.castRingHom ℚ)).Point) (G := bernardiFibre W p) (K := ℚ_[p.val])
    (bernardiActualPoint W p.val) (bernardiActualLog W p.val d)
    (fun A => U13MarkedAt F (D A) (t A) (q A))
    (fun P Q z =>
      let r := D (P+Q) * σ (q P) * σ (q Q) / (D P * D Q * σ z)
      r ≠ 0 ∧ r.valuation = 0 ∧ ‖r‖ = 1)
    (fun A => bernardiY A ≠ 0) (fun A => 0 < den A)
    (fun A => (bernardiX A).den = den A ^ 2)
    (u13_actual_marked_unit W p hW d) (rankShortZeroLaw W p hW d)

#print axioms u13_actual_marked_pair_log
end Q484.Height
