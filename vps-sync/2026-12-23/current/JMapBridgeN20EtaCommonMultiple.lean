import JMapTowerN20sigma
import Q484.Height.BernardiUniqueGlobal
import Q484.Height.BernardiChartGlobal
import Q484.Height.BernardiShrink
import Q484.Height.BernardiCompact

namespace Q484.Height
open PowerSeries Q484.Signed Filter Topology
open scoped Classical

/- Conditional input to N20quad, before the common-multiple evaluation in N20joint.
Specialize the series and convergence data to the chosen minimal model in N20sigma.
Supply loc and hz from the local chart, S and quad from the denominator and
local addition arguments. Supply norm from the original Bernardi extension
(bernardi_chart_global with the same series and parameter). This lemma transports
that normalization; it does not establish the original local parallelogram law. -/
theorem n20EtaCommonMultiple {K G F : Type*}
    [NormedField K] [CompleteSpace K] [CharZero K] [AddCommGroup G]
    [AddCommGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (loc : G →+ F) (x : G → ℚ) (z : G → K) (L : K → K)
    (hz : Tendsto z (Filter.comap loc (𝓝 (0 : F))) (𝓝 (0 : K)))
    (B P E U V D H : PowerSeries K) (b₂ : K)
    (hd : D ≠ 0) (hB : B = X * U) (hV : P * E = X * V)
    (hu : constantCoeff U = 1) (hv : constantCoeff V = 1)
    (du : constantCoeff (derivative U) = 0) (dv : constantCoeff (derivative V) = 0)
    (ode : derivative E = C (2 * (b₂ / 24)) * X * E)
    (hs : D * sigmaCurv P = H * P^2)
    (hb : D * sigmaCurv B = (H + D * C (b₂ / 12)) * B^2)
    (bern sigma exp : K → K)
    (hbern : ∀ᶠ u in 𝓝 (0 : K), SeriesValue u B (bern u))
    (hsigma : ∀ᶠ u in 𝓝 (0 : K), SeriesValue u P (sigma u))
    (hexp : ∀ᶠ u in 𝓝 (0 : K), SeriesValue u E (exp (b₂ * u^2 / 24)))
    (S : AddSubgroup G) [S.FiniteIndex] (h : G → K) :
    let b := bernardiHeight L x (bern ∘ z)
    let bη := bernardiHeight L x (fun A => sigma (z A) * exp (b₂ * z A^2 / 24))
    BernardiNormalized b h →
    (∀ A B : S, b ↑(A+B) + b ↑(A-B) = 2*b ↑A + 2*b ↑B) →
    ∃ d : ℕ, 0 < d ∧
      (∀ m : ℕ, d ∣ m → 0 < m → ∀ A : G,
        m • A ∈ S ∧ h A = bη (m • A) / (m : K)^2 ∧
        (m • A = 0 → h A = 0) ∧
        (m • A ≠ 0 → h A =
          2 * L (((Nat.sqrt (x (m • A)).den : ℚ) : K) /
            (sigma (z (m • A)) * exp (b₂ * z (m • A)^2 / 24))) / (m : K)^2)) ∧
      BernardiNormalized bη h ∧ (∀ g, BernardiNormalized bη g → g = h) := by
  intro b bη norm quad
  obtain ⟨_,near⟩ := n20_sigma_identify B P E U V D H b₂ hd hB hV hu hv du dv
    ode hs hb bern sigma exp hbern hsigma hexp
  have localEq : ∀ᶠ y in 𝓝 (0 : F), ∀ A : G, loc A = y →
      bern (z A) = sigma (z A) * exp (b₂ * z A^2 / 24) :=
    Filter.eventually_comap.mp (hz.eventually near)
  obtain ⟨W,hop,sub⟩ := bernardi_shrink (V := {y : F | ∀ A : G, loc A = y →
    bern (z A) = sigma (z A) * exp (b₂ * z A^2 / 24)}) localEq
  letI : (W.comap loc).FiniteIndex := bernardi_comap_finiteIndex loc W hop
  let T := S ⊓ W.comap loc
  have pos : 0 < T.index := AddSubgroup.index_pos
  have mem (m : ℕ) (dm : T.index ∣ m) (A : G) : m • A ∈ T := by
    obtain ⟨k,rfl⟩ := dm
    rw [mul_comm,mul_smul]
    exact T.nsmul_mem (T.nsmul_index_mem A) k
  have equal (A : G) (ha : A ∈ T) : b A = bη A := by
    have small : loc A ∈ W := ha.2
    have eq := n20_eta L x z bern sigma exp b₂ A (fun _ => sub small A rfl)
    by_cases hn : A = 0
    · subst A
      exact eq.1.trans (by simp [bη,bernardiHeight])
    · exact (eq.2 hn).trans (by simp [bη,bernardiHeight,hn])
  have val (m : ℕ) (dm : T.index ∣ m) (hm : 0 < m) (A : G) :
      h A = bη (m • A) / (m : K)^2 := by
    have ha := mem m dm A
    rw [← equal _ ha, ← norm.on_subgroup S quad _ ha.1,
      bernardi_quad_nsmul h norm.1, mul_comm,
      mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))]
  have normalized : BernardiNormalized bη h :=
    ⟨norm.1,T.index,pos,val T.index dvd_rfl pos⟩
  refine ⟨T.index,pos,?_,normalized,fun g hg => hg.unique normalized⟩
  intro m dm hm A
  refine ⟨(mem m dm A).1,val m dm hm A,?_,?_⟩
  · intro he
    rw [val m dm hm A,he]
    simp [bη,bernardiHeight]
  · intro hn
    rw [val m dm hm A]
    simp [bη,bernardiHeight,hn]

#print axioms n20EtaCommonMultiple
end Q484.Height
