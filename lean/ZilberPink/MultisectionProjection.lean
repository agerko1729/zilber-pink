import ZilberPink.InducedMatrix

/-!
# Removing the permutation part of an induced representation

An exponent killing the coset permutations makes all the
power matrices block diagonal. If the matrices on the inducing
subgroup only see the projected loop, the same holds for the
conjugation action on the span of these powers.
-/

namespace ZilberPink.Coordinates

open Function DirectImage
noncomputable section

variable {N L G : Type} [Group N] [Group L] [Group G] {r s : ℕ}
    (i : N →* G) (j : L →* G) (σ : N →* Mat r) (τ : L →* Mat s)

structure PowerProjection where
  d : ℕ
  pos : d ≠ 0
  P : Mat s →ₗ[ℂ] Mat r
  powers : ∀ n l, i n = j l → P (τ (l^d)) = σ (n^d)
  conj : ∀ n l t, i n = j l → P (τ (l * t^d * l⁻¹)) = σ n * P (τ (t^d)) * σ n⁻¹
  descends : ∀ l t, j l = 1 → τ (l * t^d * l⁻¹) = τ (t^d)

namespace CosetFrames

variable {H : Subgroup L} (F : CosetFrames H) (ρ : H →* Mat r)

def extract : Mat (F.q*r) →ₗ[ℂ] Mat r where
  toFun T a b := T (Segre.index F.ref a) (Segre.index F.ref b)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem perm_pow (t : L) (d : ℕ) : F.perm (t^d) = (F.perm t)^d := by
  induction d with
  | zero => rw [pow_zero,F.perm_one,pow_zero]; rfl
  | succ d ih =>
    rw [pow_succ,F.perm_mul,ih,pow_succ']
    rfl

def exponent := Nat.card (Equiv.Perm (Fin F.q))

theorem perm_exponent (t : L) : F.perm (t^F.exponent) = Equiv.refl _ := by
  rw [F.perm_pow,exponent,pow_card_eq_one']
  rfl

theorem extract_induce (t : H) : F.extract (F.induce ρ t.val) = ρ t := by
  ext a b
  change blocks (F.perm t.val) (fun k => ρ (F.entry t.val k)) _ _ = _
  rw [blocks_apply,F.perm_ref,if_pos rfl,F.entry_ref]

theorem mem_of_perm {t : L} (h : F.perm t = Equiv.refl _) : t ∈ H := by
  have ht := F.entry_spec t F.ref
  simp only [h,Equiv.refl_apply,F.identity,one_mul,mul_one] at ht
  exact ht ▸ (F.entry t F.ref).property

theorem induce_eq_of_perm {u v : L} (hp : F.perm u = F.perm v) (he : j u = j v)
    (hρ : ∀ a b : H, j a.val = j b.val → ρ a = ρ b) : F.induce ρ u = F.induce ρ v := by
  have h (t : Fin F.q) : ρ (F.entry u t) = ρ (F.entry v t) := by
    apply hρ
    change j ((F.rep t)⁻¹ * (u * F.rep (F.perm u t))) = j ((F.rep t)⁻¹ * (v * F.rep (F.perm v t)))
    simp only [map_mul,he,hp]
  change blocks (F.perm u) (fun k => ρ (F.entry u k)) = blocks (F.perm v) (fun k => ρ (F.entry v k))
  rw [hp,funext h]

theorem exists_powerProjection (hv : ∀ l : H, ∃ n, i n = j l.val)
    (he : ∀ (l : H) n, i n = j l.val → ρ l = σ n) :
    Nonempty (PowerProjection i j σ (F.induce ρ)) := by
  let d := F.exponent
  have hp (t : L) : F.perm (t^d) = Equiv.refl _ := F.perm_exponent t
  have hc (l t : L) : F.perm (l*t^d*l⁻¹) = Equiv.refl _ := by
    rw [show l*t^d*l⁻¹ = (l*t*l⁻¹)^d from map_pow (MulAut.conj l) t d,hp]
  have h (l : L) (hl : F.perm l = Equiv.refl _) (n : N) (hn : i n = j l) :
      F.extract (F.induce ρ l) = σ n :=
    (F.extract_induce ρ ⟨l,F.mem_of_perm hl⟩).trans (he _ n hn)
  refine ⟨⟨d,Nat.card_pos.ne',F.extract,fun n l hn => h _ (hp l) _ (by rw [map_pow,map_pow,hn]),
    fun n l t hn => ?_,fun l t hl => ?_⟩⟩
  · obtain ⟨a,ha⟩ := hv ⟨t^d,F.mem_of_perm (hp t)⟩
    change i a = j (t^d) at ha
    have h' : i (n*a*n⁻¹) = j (l*t^d*l⁻¹) := by simp only [map_mul,map_inv,ha,hn]
    rw [h _ (hp t) _ ha,h _ (hc l t) _ h',map_mul,map_mul]
  apply F.induce_eq_of_perm j ρ ((hc l t).trans (hp t).symm)
    (by simp only [map_mul,map_inv,hl,one_mul,inv_one,mul_one])
  intro a b hab
  obtain ⟨n,hn⟩ := hv a
  exact (he a n hn).trans (he b n (hn.trans hab)).symm

end CosetFrames
end
end ZilberPink.Coordinates
