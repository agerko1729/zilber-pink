import ZilberPink.HodgeHeight.Discriminant

/-!
# A discriminant bound independent of the polarization

The order is saturated in the integral matrix lattice. Every additive
dual basis vector therefore extends to the whole lattice, on which the
ordinary trace pairing is unimodular.
-/

namespace ZilberPink.Coordinates.HodgeCommutant

open Set Matrix EndHodge GradingProjector Module
open private lattice liftEntry trace_fixed from ZilberPink.HodgeHeight.IntegralLattice
open private integral_mem norm_int from ZilberPink.HodgeHeight.Discriminant
noncomputable section
variable {r n : ℕ}
local notation "E" => r*r
local notation "I" => Fin (r*r) × Fin (r*r)

private theorem lattice_splits (G : Set (Mat r)) :
    ∃ p : (I → ℤ) →ₗ[ℤ] lattice G, ∀ v : lattice G, p v = v := by
  let f : (I → ℤ) →ₗ[ℤ] (G → Mat E) :=
    { toFun := fun v g => action g.val * liftEntry v - liftEntry v * action g.val
      map_add' := by intros; funext g; simp only [Pi.add_apply, map_add, add_mul, mul_add]; abel
      map_smul' := by
        intros; funext g
        simp only [Pi.smul_apply, map_smul, Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply] }
  have h (v) : f v = 0 ↔ v ∈ lattice G := by
    refine ⟨fun hv g hg => sub_eq_zero.mp (congrFun hv ⟨g, hg⟩), ?_⟩
    exact fun hv => funext fun g => sub_eq_zero.mpr (hv _ g.property)
  letI : Module.IsTorsionFree ℤ f.range := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro c x hx
    by_cases hc : c = 0
    · exact .inl hc
    right
    apply Subtype.ext
    funext g i j
    have he := congrArg (fun y : f.range => y.val g i j) hx
    change c • x.val g i j = 0 at he
    rw [zsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (Int.cast_ne_zero.mpr hc)
  letI : Module.Free ℤ f.range := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  let p := LinearMap.id - s.comp f.rangeRestrict
  have hp (v) : p v ∈ lattice G := by
    apply (h _).mp
    have he := LinearMap.congr_fun hs (f.rangeRestrict v)
    change f (v - s (f.rangeRestrict v)) = 0
    rw [map_sub, show f (s (f.rangeRestrict v)) = f v from congrArg Subtype.val he, sub_self]
  refine ⟨p.codRestrict _ hp, fun v => Subtype.ext ?_⟩
  change v.val - s (f.rangeRestrict v.val) = v.val
  rw [show f.rangeRestrict v.val = 0 from Subtype.ext ((h _).mpr v.property), map_zero, sub_zero]

private theorem dual_basis {G : Set (Mat r)} (Y : Fin n → Mat E)
    (hy : ∀ i, Y i ∈ integralCommutant G) (hli : LinearIndependent ℂ Y)
    (hs : integralCommutant G ⊆ Submodule.span ℤ (range Y)) :
    ∃ Z : Fin n → Mat E, (∀ i, FixedSpan.Integral (Z i)) ∧
      ∀ i j, (Y i * Z j).trace = (1 : Mat n) i j := by
  classical
  let f := liftEntry.comp (lattice G).subtype
  have hf : Function.Injective f := by
    intro v w h
    apply Subtype.ext
    funext ⟨i, j⟩
    exact Int.cast_injective (congrFun (congrFun h i) j)
  have hv (i) : ∃ v : lattice G, f v = Y i := by
    choose a ha using (hy i).1
    let v : I → ℤ := fun p => a p.1 p.2
    have he : liftEntry v = Y i := Matrix.ext ha
    exact ⟨⟨v, fun T ht => by rw [he]; exact (hy i).2 T ht⟩, he⟩
  choose v hv using hv
  have he : f ∘ v = Y := funext hv
  have hi : LinearIndependent ℤ (f ∘ v) :=
    he.symm ▸ hli.restrict_scalars (by simpa using (Int.cast_injective (α := ℂ)))
  have ht : ⊤ ≤ Submodule.span ℤ (range v) := by
    intro w _
    have hw := hs (show f w ∈ integralCommutant G from ⟨fun i j => ⟨w.val (i, j), rfl⟩, w.property⟩)
    rw [←he, range_comp, ←Submodule.map_span] at hw
    obtain ⟨u, hu, h⟩ := hw
    exact hf h ▸ hu
  let b := Basis.mk (hi.of_comp f) ht
  obtain ⟨p, hp⟩ := lattice_splits G
  let A := LinearMap.toMatrix' (b.equivFun.toLinearMap.comp p)
  let Z (j : Fin n) : Mat E := fun k l => A j (l, k)
  refine ⟨Z, fun _ _ _ => ⟨_, rfl⟩, fun i j => ?_⟩
  have h : A.mulVec (v i).val j = if i = j then 1 else 0 := by
    rw [show A.mulVec (v i).val = b.equivFun (p (v i).val) from LinearMap.toMatrix'_mulVec _ _, hp]
    rw [show v i = b i from (Basis.mk_apply _ _ _).symm]
    simp
  rw [←hv i]
  change (∑ l, ∑ k, ((v i).val (l, k) : ℂ) * (A j (l, k) : ℂ)) = if i = j then 1 else 0
  simpa only [mulVec, dotProduct, Fintype.sum_prod_type, Int.cast_sum, Int.cast_mul,
    mul_comm, Int.cast_ite, Int.cast_one, Int.cast_zero] using congrArg (fun z : ℤ => (z : ℂ)) h

variable {Q : Matrix (Fin r) (Fin r) ℚ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
local notation "G" => pointGroup w a B
local notation "H" => Submodule.span ℂ (pack '' integralCommutant G)

/-- The discriminant divides a power of any integer clearing the
commutant projector. The exponent depends only on the fiber rank. -/
theorem discriminant_dvd (hB : Polarized w a Q B) (P : Projector (form (form Q)) H)
    {d : ℤ} (hd : FixedSpan.Integral ((d : ℂ) • P.val)) :
    discriminant G ∣ d.natAbs ^ (E * E) := by
  obtain ⟨n, hn, Y, hy, hi, hs, ht⟩ := integral_basis G
  obtain ⟨Z, hz, hzy⟩ := dual_basis Y hy hi hs
  let t (j : Fin n) := (d : ℂ) • P.val.mulVec (pack (Z j))
  have hmem (j : Fin n) : unpack (t j) ∈ integralCommutant G := by
    apply integral_mem ((H).smul_mem _ (P.lands _))
    choose A hA using hd
    have hu : Tensor.IntegralVec (pack (Z j)) := fun i => hz j _ _
    choose v hv using hu
    rw [←smul_mulVec]
    exact fun i => ⟨∑ k, A i k * v k, by simp only [Int.cast_sum, Int.cast_mul, hA, hv, mulVec, dotProduct]⟩
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℤ).mp (hs (hmem j))
  let S : Matrix (Fin n) (Fin n) ℤ := fun i j => c j i
  let T := (Int.castRingHom ℂ).mapMatrix S
  have he : gram Y * T = (d : ℂ) • (1 : Mat n) := by
    ext i j
    change (∑ k, (Y i * Y k).trace * (c j k : ℂ)) = (d : ℂ) * (1 : Mat n) i j
    have hf : (∑ k, (c j k : ℂ) • Y k) = unpack (t j) := by
      simpa only [Int.cast_smul_eq_zsmul] using hc j
    calc
      _ = (Y i * unpack (t j)).trace := by
        rw [←hf, Matrix.mul_sum]
        simp only [Matrix.mul_smul, trace_sum, trace_smul, smul_eq_mul, mul_comm]
      _ = t j ⬝ᵥ pack (Y i).transpose := by
        rw [trace_mul_comm, ←pack_trace, pack_unpack]
      _ = (d : ℂ) * (pack (Z j) ⬝ᵥ pack (Y i).transpose) := by
        unfold t
        rw [smul_dotProduct, smul_eq_mul, dotProduct_comm (P.val.mulVec _),
          ←dotProduct_transpose_mulVec, trace_fixed hB P (hy i)]
      _ = _ := by rw [pack_trace, trace_mul_comm, hzy]
  have hc' : ‖(gram Y * T).det‖ = ‖((d : ℂ) • (1 : Mat n)).det‖ := congrArg (fun M => ‖M.det‖) he
  have hT : (S.det : ℂ) = T.det := (Int.castRingHom ℂ).map_det S
  rw [det_mul, det_smul, det_one, Fintype.card_fin, mul_one, norm_mul, norm_pow,
    ←discriminant_eq Y hy hi hs ht, ←hT, norm_int, norm_int] at hc'
  have hu : discriminant G ∣ d.natAbs ^ n := ⟨S.det.natAbs, by exact_mod_cast hc'.symm⟩
  exact hu.trans (pow_dvd_pow _ hn)

/-- The discriminant in turn clears the commutant projector, up to sign. -/
theorem discriminant_clears (hB : Polarized w a Q B) (P : Projector (form (form Q)) H) :
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs = discriminant G ∧ FixedSpan.Integral ((d : ℂ) • P.val) := by
  obtain ⟨_, _, Y, hy, hi, hs, ht⟩ := integral_basis G
  obtain ⟨d, he⟩ := gram_integral (fun i => (hy i).1)
  obtain ⟨hn, hp⟩ := gram_clears hB Y hy hi ht P
  have h := discriminant_eq Y hy hi hs ht
  rw [←he, norm_int, Nat.cast_inj] at h
  rw [←he] at hp hn
  exact ⟨d, by exact_mod_cast hn, h.symm, hp⟩

end
end ZilberPink.Coordinates.HodgeCommutant
