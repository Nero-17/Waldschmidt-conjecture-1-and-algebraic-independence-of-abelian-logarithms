import Q484.HeightFull.ActualBatches
import Q484.SignedDirection.Fine

namespace Q484.Signed
open Module PowerSeries Filter Topology Q484.Height Q484.Mixed Q484.Crystal Q484.HeightGrid
open scoped Classical

/-- Identify the two indexed families using the ordered representative of each pair. -/
theorem directionEntries_of_actual_height
    {E G L K I : Type} [AddCommGroup E] [Module ℚ E] [AddCommGroup G]
    [Field L] [CharZero L] [Field K] [CharZero K] [LinearOrder I]
    (P : I → G) (q : G →+ K) (h : G → K) (emb : K →ₐ[ℚ] L)
    (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L)
    (hs : ∀ x y, T x y = T y x) (b : Basis I ℚ E)
    (hq : ∀ i, Q (b i) = emb (q (P i)))
    (ht : ∀ i j, T (b i) (b j) = emb (heightPolar h (P i) (P j)))
    (hi : AlgebraicIndependent ℚ
      (emb ∘ Sum.elim (fun i => q (P i)) (bernardiGridHeight h P))) :
    AlgebraicIndependent ℚ (directionEntries Q T hs b) := by
  have eq : directionEntries Q T hs b =
      emb ∘ Sum.elim (fun i => q (P i)) (bernardiGridHeight h P) := by
    funext z
    rcases z with i | z
    · exact hq i
    · obtain ⟨j,rfl⟩ := (pairIndexEquiv I).surjective z
      change T (b j.val.1) (b j.val.2) = emb (bernardiGridHeight h P (pairIndexEquiv I j))
      rw [bernardiGridHeight_apply]
      exact ht _ _
  rw [eq]
  exact hi

local instance directionPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
variable {I : Type} [LinearOrder I] [Fintype I]
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
set_option maxHeartbeats 4500000 in
set_option maxRecDepth 4096 in
theorem directionEntries_of_actual_batches (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes)
    [AddGroup.FG (W.map (Int.castRingHom ℚ)).Point] (hW : W.Δ ≠ 0)
    [∀ q, TopologicalSpace (bernardiFibre W q)] [∀ q, IsTopologicalAddGroup (bernardiFibre W q)]
    [∀ q, CompactSpace (bernardiFibre W q)] [∀ q, T2Space (bernardiFibre W q)]
    [∀ q, TotallyDisconnectedSpace (bernardiFibre W q)]
    (lift : ∀ q : Nat.Primes, ∃ x y z : bernardiFibre W q → ℚ_[q.val],
      ContinuousAt x 0 ∧ ContinuousAt y 0 ∧ ContinuousAt z 0 ∧
      x 0 = 0 ∧ y 0 ≠ 0 ∧ z 0 = 0 ∧
      ∀ᶠ A in 𝓝 0, A ≠ 0 → z A ≠ 0 ∧
        x A = bernardiActualX W q.val A * z A ∧ y A = bernardiActualY W q.val A * z A)
    (e : ℚ_[p.val] → bernardiFibre W p)
    (he : Filter.map e (𝓝 0) = 𝓝 0)
    (ha : ∀ᶠ z : ℚ_[p.val] × ℚ_[p.val] in 𝓝 0, e (z.1+z.2) = e z.1 + e z.2)
    (a : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])))
    (ht : ∀ᶠ z in 𝓝 0, a.t z = bernardiProjectiveT W p.val
      (bernardiActualX W p.val (e z)) (bernardiActualY W p.val (e z)))
    (complexChart : BernardiAnalytic ((bernardiCurve W).map (algebraMap ℚ ℂ)))
    (g : PowerSeries ℂ) (cg : constantCoeff g = 1) (dg : constantCoeff (derivative g) = 0)
    (f df : ℂ → ℂ) (hf : ∀ z, SeriesValue z (X*g) (f z))
    (hd : ∀ z, SeriesValue z (derivative (X*g)) (df z))
    (curv : ∀ᶠ z in 𝓝 (0 : ℂ), ∃ u : ℂ,
      SeriesValue z (derivative (derivative (X*g))) u ∧
      complexChart.w z*(u*f z-(df z)^2) =
        -(complexChart.t z+(((W.b₂ : ℚ)/12 : ℚ) : ℂ)*complexChart.w z)*(f z)^2)
    (fw : ∀ z v q, BernardiEntireIdentity f df z v q)
    (P : I → (W.map (Int.castRingHom ℚ)).Point) (free : LinearIndependent ℤ P) :
    ∃ (R : PowerSeries ℚ) (d : SigmaFormalChart (bernardiCurve W) R)
      (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
      (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
      (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val]),
      (∀ᶠ A in comap (bernardiActualPoint W p.val) (𝓝 0),
        q A = bernardiActualLog W p.val d (bernardiActualPoint W p.val A)) ∧
      NormalizedLog p.val (RingHom.id ℚ_[p.val]) l ∧
      let R₀ := PowerSeries.map (algebraMap ℚ ℚ_[p.val]) R
      let norm := BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
        (fun B => bernardiSum R₀ (q B)))
      norm h ∧ (∀ h', norm h' → h' = h) ∧
      ∃ k : ℕ, 0 < k ∧ ∀ m : ℕ, 0 < m → k ∣ m →
      ∀ (s : I → ℚ_[p.val]) (U : Matrix (Fin 2) (Fin 2) ℂ)
        (v : I → ℂ × ℂ) (Z : PairIndex I → ℂ) (ε n : ℤ), n ≠ 0 → U.det ≠ 0 →
      let chi := fun i => cmZeta ((bernardiCurve W).map (algebraMap ℚ ℚ_[p.val])) R₀
        ((m : ℚ_[p.val]) * q (P i))
      let x := bernardiGridFrame l (bernardiSum (R₀ + C ((W.b₂ : ℚ_[p.val])/12))) bernardiX q P m chi s
      StoppedBatches (fun j : PairIndex I => j.val.1) (fun j => j.val.2) ε n U v Z p.val x →
      ∀ {E L : Type} [AddCommGroup E] [Module ℚ E] [Field L] [CharZero L]
        (emb : ℚ_[p.val] →ₐ[ℚ] L) (Q : E →ₗ[ℚ] L) (T : E →ₗ[ℚ] E →ₗ[ℚ] L)
        (hs : ∀ x y, T x y = T y x) (b : Basis I ℚ E),
        (∀ i, Q (b i) = emb (q (P i))) →
        (∀ i j, T (b i) (b j) = emb (heightPolar h (P i) (P j))) →
        AlgebraicIndependent ℚ (directionEntries Q T hs b) := by
  obtain ⟨R,d,q,l,h,eq,hl,hh,uniq,k,hk,indep⟩ :=
    actual_height_from_batches W p hW lift e he ha a ht complexChart g cg dg f df hf hd curv fw P free
  refine ⟨R,d,q,l,h,eq,hl,hh,uniq,k,hk,?_⟩
  intro m hm div s U v Z ε n hn hU chi frame data E L _ _ _ _ emb Q T hs b hq hT
  exact directionEntries_of_actual_height P q h emb Q T hs b hq hT
    (indep m hm div s U v Z ε n hn hU data (F := ℚ) emb).2

#print axioms directionEntries_of_actual_height
#print axioms directionEntries_of_actual_batches
end Q484.Signed
