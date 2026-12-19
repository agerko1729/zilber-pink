import ZilberPink.ZLHeight
import ZilberPink.ListVanishing

/-!
# One number field for a fixed finite family of low equations

Each test may start with its own number field. The number
of fields joined here is bounded independently of the scale.
-/

namespace ZilberPink.Precision

open Filter MvPolynomial Separation

variable {l : Filter ℕ} {u : ℕ → ℕ} {n : ℕ} {I J : Type}

theorem LowHeight.exists_budget {f : ℕ → MvPolynomial I ℂ} (hf : LowHeight l u f) :
    ∃ b, Subpower l b u ∧ ∀ᶠ a in l, f a ∈ tests I (b a) := by
  obtain ⟨D,d,h,hD,hd,hh,hrep⟩ := hf
  refine ⟨fun a => max (d a) (max (D a) (h a)),hd.max (hD.max hh),?_⟩
  filter_upwards [hrep] with a ha
  obtain ⟨K,hK,hF,σ,q,hr,hq,hv,he⟩ := ha
  letI := hK
  letI := hF
  exact ⟨K,hK,hF,σ,q,hr.trans (le_max_left ..),hq.trans ((le_max_left ..).trans (le_max_right ..)),
    (show CoeffHeight q _ from hv).mono ((le_max_right ..).trans (le_max_right ..)),he⟩

theorem totalDegree_le_of_test {b : ℕ} {p : MvPolynomial I ℂ} (hp : p ∈ tests I b) :
    p.totalDegree ≤ b := by
  obtain ⟨K,hK,hF,σ,q,_,hq,_,he⟩ := hp
  letI := hK
  letI := hF
  simpa only [he,totalDegree,support_map_of_injective _ σ.injective] using hq

theorem exists_common_budget [Finite I] {p : ℕ → I → MvPolynomial (Fin n) ℂ}
    (hu : Tendsto u l atTop) (hp : ∀ i, LowHeight l u (fun a => p a i)) :
    ∃ b, Subpower l b u ∧ ∀ᶠ a in l,
      ∃ (L : CoeffField) (_ : NumberField L) (N : ℕ), Module.finrank ℚ L ≤ b a ∧
      0 < N ∧ N ≤ 2^(b a) ∧ ∀ i, (p a i).totalDegree ≤ b a ∧ ClearPoly L N (b a) (p a i) := by
  classical
  let _ := Fintype.ofFinite I
  have hf (s : Finset I) : ∃ b, Subpower l b u ∧ ∀ᶠ a in l,
      ∃ (L : CoeffField) (_ : NumberField L) (N : ℕ), Module.finrank ℚ L ≤ b a ∧
      0 < N ∧ N ≤ 2^(b a) ∧ ∀ i ∈ s, (p a i).totalDegree ≤ b a ∧ ClearPoly L N (b a) (p a i) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨L,hL,_⟩ := clear_finite ∅ (by simp)
      refine ⟨_,subpower_const hu (Module.finrank ℚ L),.of_forall fun a => ?_⟩
      exact ⟨L,hL,1,le_rfl,by decide,one_le_pow₀ (by decide),by simp⟩
    | @insert i s hi ih =>
      obtain ⟨b,hb,he⟩ := ih
      obtain ⟨k,hk,ht⟩ := (hp i).exists_budget
      let c := fun a => b a * k a + (b a + k a^2 * (k a+1)^n) + k a + k a^2
      have hc : Subpower l c u :=
        (((hb.mul hk).add hu (hb.add hu ((hk.pow 2).mul ((hk.add hu (subpower_const hu 1)).pow n)))).add
          hu hk).add hu (hk.pow 2)
      refine ⟨c,hc,?_⟩
      filter_upwards [he,ht] with a ha hv
      obtain ⟨L,hL,N,hr,hN,hn,hp'⟩ := ha
      letI := hL
      obtain ⟨K,hK,M,hle,hk',hM,hm,hq⟩ := clear_test hv L
      have hd := totalDegree_le_of_test hv
      have hcard : (p a i).support.card ≤ (k a+1)^n := by
        refine (support_card_bound _).trans ?_
        rw [Fintype.card_fin]
        gcongr
      have hden : N*M ≤ 2^(c a) := calc
        _ ≤ 2^(b a) * 2^(k a^2 * (p a i).support.card) := Nat.mul_le_mul hn hm
        _ ≤ 2^(c a) := by
          rw [← pow_add]
          apply Nat.pow_le_pow_right (by decide)
          have := Nat.mul_le_mul_left (k a^2) hcard
          unfold c
          omega
      refine ⟨K,hK,N*M,hk'.trans ((Nat.mul_le_mul_right _ hr).trans (by unfold c; omega)),
        Nat.mul_pos hN hM,hden,fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨hd.trans (by unfold c; omega),fun e =>
          ((hq e).of_dvd (dvd_mul_left ..)).mono (by unfold c; omega)⟩
      obtain ⟨ht',hp''⟩ := hp' j hj
      have hbc : b a ≤ c a := by unfold c; omega
      exact ⟨ht'.trans hbc,fun e => (((hp'' e).of_le hle).of_dvd (dvd_mul_right ..)).mono hbc⟩
  simpa only [Finset.mem_univ,forall_true_left] using hf Finset.univ

theorem lowMatrix_of_entries [Finite I] [Finite J] {p : ℕ → Matrix I J (MvPolynomial (Fin n) ℂ)}
    (hu : Tendsto u l atTop) (hp : ∀ i j, LowHeight l u (fun a => p a i j)) :
    LowMatrix l u p := by
  obtain ⟨b,hb,h⟩ := exists_common_budget hu (fun ij : I × J => hp ij.1 ij.2)
  refine ⟨b,b,_,hb,hb,(hb.add hu hb).add hu hb,?_⟩
  filter_upwards [h] with a ha
  obtain ⟨L,hL,N,hr,hN,hn,hp'⟩ := ha
  letI := hL
  choose q hq he hh using fun i j => (hp' (i,j)).2.exists_preimage hN hn
  exact ⟨L,inferInstance,hL,algebraMap L ℂ,q,hr,
    fun i j => ⟨(he i j).le.trans (hp' (i,j)).1,hh i j,hq i j⟩⟩

end ZilberPink.Precision
