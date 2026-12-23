import Q484.Height.WeierstrassAdele

namespace Q484.PackSeven
open Q484.Height WeierstrassCurve.Affine

/- N18kummer 条件支援，所列 work/closure/pack1431/N18.txt 未找到。
   回接 elliptic_marked_image 时，用同一实际曲线 E、扩域 L、标记 P 和素数 ℓ。
   q、hq、step 由兼容除点塔替换，div 由该层乘法满射替换。
   finiteIndex、large 由塔上有限指数及素数选择替换，basis 取原扭点基。
   对原提升 q' 和 hq'，用以下共同右逆给出 kummer，用 weierstrassKummer_diff
   给出 diff。原件到位后须消去上述条件参数并复验。 -/
theorem n18KummerChosenDivision {I K : Type*} [Field K]
    (E : WeierstrassCurve.Affine K) (L : Type*) [Field L] [Algebra K L]
    [DecidableEq L] [DecidableEq K]
    (P : I → E.Point) (q : Nat.Primes → ℕ → I → Point (E.baseChange L))
    (hq : ∀ l i, l.val • q l 0 i = weierstrassBasePoint E L (P i))
    (step : ∀ l n i, l.val • q l (n+1) i = q l n i)
    (ℓ : Nat.Primes)
    (basis : killedBy ℓ.val (Point (E.baseChange L)) ≃+ (ZMod ℓ.val × ZMod ℓ.val))
    (div : Function.Surjective (fun a : Point (E.baseChange L) => ℓ.val • a))
    (finiteIndex : 0 < (adelicKummerMap E L P q hq step).range.index)
    (large : (adelicKummerMap E L P q hq step).range.index < ℓ.val) :
    letI := weierstrassKernelAction E L ℓ.val
    ∃ s : (I → ZMod ℓ.val × ZMod ℓ.val) → weierstrassKernel E L ℓ.val,
      ∀ u (q' : I → Point (E.baseChange L))
        (hq' : ∀ i, ℓ.val • q' i = weierstrassBasePoint E L (P i)),
        weierstrassKummer E L ℓ.val basis P q' hq' (s u) = u ∧
        ∀ i, s u • q' i - q' i = (basis.symm (u i)).val ∧
          ∀ n : ℤ, s u • (n • q' i) - n • q' i = n • (basis.symm (u i)).val := by
  letI := weierstrassKernelAction E L ℓ.val
  have sur := weierstrassKummer_of_adelic_index E L P q hq step ℓ basis div finiteIndex large
  choose s hs using sur
  refine ⟨s,?_⟩
  intro u q' hq'
  have hu : weierstrassKummer E L ℓ.val basis P q' hq' (s u) = u := by
    rw [← weierstrassKummer_independent E L ℓ.val basis P (q ℓ 0) (hq ℓ) q' hq']
    exact hs u
  refine ⟨hu,fun i => ?_⟩
  have diff := weierstrassKummer_diff E L ℓ.val basis P q' hq' (s u) i
  change s u • q' i - q' i =
    (basis.symm (weierstrassKummer E L ℓ.val basis P q' hq' (s u) i)).val at diff
  rw [hu] at diff
  refine ⟨diff,fun n => ?_⟩
  rw [smul_comm (s u) n, ← smul_sub, diff]

#print axioms n18KummerChosenDivision
end Q484.PackSeven
