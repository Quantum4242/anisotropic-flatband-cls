import Mathlib
open scoped BigOperators
set_option maxHeartbeats 500000
set_option maxRecDepth 4000

namespace CLSConnectivity

/-- Mass balance for a finite convolution equation, with an integer-valued
mask constant under every translation by a nonzero coefficient of t. -/
theorem masked_mass {G : Type*} [AddCommGroup G]
    (B C : Finset G) (D N m : G → ℤ) (t : G → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hout : ∀ x ∉ C, N x = 0)
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (N x : ℂ))
    (hm : ∀ x b, t x ≠ 0 → m (x+b) = m b) :
    ((∑ b ∈ B, D b * m b : ℤ) : ℂ) * (∑' x, t x) =
      ((∑ b ∈ C, N b * m b : ℤ) : ℂ) := by
  classical
  have ht' : Summable t := ht.of_norm_bounded (fun _ => le_rfl)
  have hshift (b : G) :
      Summable (fun x => (m x : ℂ) * t (x-b)) ∧
      (∑' x, (m x : ℂ) * t (x-b)) = (m b : ℂ) * (∑' x, t x) := by
    let e : G ≃ G :=
      { toFun := fun x => x+b
        invFun := fun x => x-b
        left_inv := fun x => add_sub_cancel_right x b
        right_inv := fun x => sub_add_cancel x b }
    have he (x : G) : (m (e x) : ℂ) * t (e x-b) = (m b : ℂ) * t x := by
      change (m (x+b) : ℂ) * t (x+b-b) = _
      rw [add_sub_cancel_right]
      by_cases h : t x = 0
      · simp [h]
      · rw [hm x b h]
    constructor
    · apply e.summable_iff.mp
      change Summable (fun x => (m (e x) : ℂ) * t (e x-b))
      simp_rw [he]
      exact ht'.mul_left _
    · calc
        _ = ∑' x, (m (e x) : ℂ) * t (e x-b) :=
          (e.tsum_eq (fun x => (m x : ℂ) * t (x-b))).symm
        _ = ∑' x, (m b : ℂ) * t x := tsum_congr he
        _ = _ := tsum_mul_left
  push_cast
  calc
    (∑ b ∈ B, (D b : ℂ) * (m b : ℂ)) * (∑' x, t x) =
        ∑ b ∈ B, (D b : ℂ) * ((m b : ℂ) * (∑' x, t x)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = ∑ b ∈ B, ∑' x, (D b : ℂ) * ((m x : ℂ) * t (x-b)) := by
      apply Finset.sum_congr rfl
      intro b hb
      rw [tsum_mul_left, (hshift b).2]
    _ = ∑' x, ∑ b ∈ B, (D b : ℂ) * ((m x : ℂ) * t (x-b)) := by
      rw [Summable.tsum_finsetSum (fun b hb => ((hshift b).1).mul_left (D b : ℂ))]
    _ = ∑' x, (N x : ℂ) * (m x : ℂ) := by
      apply tsum_congr
      intro x
      rw [← hker x, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = ∑ b ∈ C, (N b : ℂ) * (m b : ℂ) := by
      apply tsum_eq_sum (s := C)
      intro x hx
      simp [hout x hx]

abbrev Site := ℤ × ℤ
def offSites : Finset Site := {(-2, -2), (-2, -1), (-2, 0), (-2, 1), (-2, 2), (0, -2), (0, -1), (0, 1), (0, 2), (2, -2), (2, -1), (2, 0), (2, 1), (2, 2)}
def numSites : Finset Site := {(-1, -1), (-1, 0), (-1, 1), (1, -1), (1, 0), (1, 1)}
def d0 : ℤ := 999920006
def offTable (x : Site) : ℤ :=
  if x = (-2, -2) ∨ x = (-2, 2) ∨ x = (0, -2) ∨ x = (0, 2) ∨ x = (2, -2) ∨ x = (2, 2) then 1 else
  if x = (-2, -1) ∨ x = (-2, 1) ∨ x = (0, -1) ∨ x = (0, 1) ∨ x = (2, -1) ∨ x = (2, 1) then 39996 else
  if x = (-2, 0) ∨ x = (2, 0) then 399920006 else
  0
def numTable (x : Site) : ℤ :=
  if x = (-1, -1) ∨ x = (-1, 1) ∨ x = (1, -1) ∨ x = (1, 1) then 20000 else
  if x = (-1, 0) ∨ x = (1, 0) then 399960000 else
  0

def di (x : Site) : ℤ := if x ∈ offSites then offTable x else 0
def ni (x : Site) : ℤ := if x ∈ numSites then numTable x else 0

def B : Finset Site := insert 0 offSites

def D (x : Site) : ℤ := if x = 0 then d0 else di x

lemma not_mem_off_zero : (0 : Site) ∉ offSites := by decide
lemma sumD : ∑ x ∈ B, D x = 1800000000 := by decide
lemma sumN : ∑ x ∈ numSites, ni x = 800000000 := by decide
lemma Dnonneg : ∀ x ∈ B, 0 ≤ D x := by decide
lemma Nnonneg : ∀ x ∈ numSites, 0 ≤ ni x := by decide
lemma num_center : ∀ x ∈ numSites, x.2 = 0 → x = (1,0) ∨ x = (-1,0) := by decide
lemma smallN : (∑ x ∈ numSites, if x.2 = 0 then 0 else ni x) = 80000 := by decide
lemma zero_mem_B : (0 : Site) ∈ B := by decide


lemma sum_offSites_explicit (f : Site → ℤ) :
    (∑ x ∈ offSites, f x) =
      f (-2,-2) + f (-2,-1) + f (-2,0) + f (-2,1) + f (-2,2) +
      f (0,-2) + f (0,-1) + f (0,1) + f (0,2) +
      f (2,-2) + f (2,-1) + f (2,0) + f (2,1) + f (2,2) := by
  classical
  simp [offSites, Finset.sum_insert] <;> ac_rfl

lemma sum_numSites_explicit (f : Site → ℤ) :
    (∑ x ∈ numSites, f x) =
      f (-1,-1) + f (-1,0) + f (-1,1) +
      f (1,-1) + f (1,0) + f (1,1) := by
  classical
  simp [numSites, Finset.sum_insert] <;> ac_rfl

lemma mask_equation (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ))
    (m : Site → ℤ) (hm : ∀ x b, t x ≠ 0 → m (x+b) = m b) :
    9 * (∑ b ∈ numSites, ni b * m b) = 4 * (∑ b ∈ B, D b * m b) := by
  have hout : ∀ x ∉ numSites, ni x = 0 := by
    intro x hx
    simp [ni, hx]
  have htotal := masked_mass B numSites D ni (fun _ => 1) t ht hout hker (fun _ _ _ => rfl)
  simp only [mul_one, sumD, sumN] at htotal
  have hM : (∑' x, t x) = (4/9 : ℂ) := by
    norm_num at htotal
    linear_combination htotal / 1800000000
  have h := masked_mass B numSites D ni m t ht hout hker hm
  rw [hM] at h
  have he : (9 : ℂ) * ((∑ b ∈ numSites, ni b * m b : ℤ) : ℂ) =
      4 * ((∑ b ∈ B, D b * m b : ℤ) : ℂ) := by
    linear_combination -9*h
  exact_mod_cast he

noncomputable def mask (H : AddSubgroup Site) (v x : Site) : ℤ := by
  classical
  exact if x-v ∈ H then 1 else 0

lemma mask_nonneg (H : AddSubgroup Site) (v x : Site) : 0 ≤ mask H v x := by
  unfold mask
  split <;> omega

lemma mask_le_one (H : AddSubgroup Site) (v x : Site) : mask H v x ≤ 1 := by
  unfold mask
  split <;> omega

lemma mask_invariant (H : AddSubgroup Site) (v x b : Site) (hx : x ∈ H) :
    mask H v (x+b) = mask H v b := by
  classical
  have he : x+b-v = x+(b-v) := by abel
  have hh : x+b-v ∈ H ↔ b-v ∈ H := by
    rw [he]
    constructor
    · intro h
      have h' := H.sub_mem h hx
      have he' : x + (b-v) - x = b-v := by abel
      rwa [he'] at h'
    · exact H.add_mem hx
  change (if x+b-v ∈ H then (1 : ℤ) else 0) =
    (if b-v ∈ H then 1 else 0)
  rw [hh]

/-- A proper subgroup containing the hopping support cannot satisfy the exact
integer denominator equation. This is a connectivity certificate, not a
claim that a specific pair of nearest-neighbor coefficients is nonzero. -/
theorem subgroup_full (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ))
    (H : AddSubgroup Site) (hH : ∀ x, t x ≠ 0 → x ∈ H) : H = ⊤ := by
  classical
  have hmass (v : Site) := mask_equation t ht hker (mask H v)
    (fun x b hx => mask_invariant H v x b (hH x hx))
  have hfirst : ((1,0) : Site) ∈ H := by
    by_contra hno
    have hneg : ((-1,0) : Site) ∉ H := by
      intro h
      apply hno
      have hh := H.neg_mem h
      simpa using hh
    have hd : d0 ≤ ∑ x ∈ B, D x * mask H 0 x := by
      have hz : D 0 * mask H 0 0 = d0 := by simp [D,mask]
      rw [← hz]
      apply Finset.single_le_sum (f := fun x => D x * mask H 0 x) _ zero_mem_B
      intro x hx
      exact mul_nonneg (Dnonneg x hx) (mask_nonneg H 0 x)
    have hn : (∑ x ∈ numSites, ni x * mask H 0 x) ≤ 80000 := by
      rw [← smallN]
      apply Finset.sum_le_sum
      intro x hx
      by_cases h0 : x.2 = 0
      · have hm0 : mask H 0 x = 0 := by
          rcases num_center x hx h0 with he | he
          · simp [he, mask, hno]
          · simp [he, mask, hneg]
        simp [h0, hm0]
      · rw [if_neg h0]
        calc
          _ ≤ ni x * 1 := mul_le_mul_of_nonneg_left (mask_le_one H 0 x) (Nnonneg x hx)
          _ = _ := mul_one _
    have h := hmass 0
    norm_num [d0] at hd
    omega
  have hhorizontal (z : ℤ) : ((z,0) : Site) ∈ H := by
    have hh := H.zsmul_mem hfirst z
    simpa using hh
  have hmrow (v x : Site) : mask H v x = mask H v (0,x.2) := by
    have hh := mask_invariant H v (x.1,0) (0,x.2) (hhorizontal x.1)
    simpa using hh
  have hsecond : ((0,1) : Site) ∈ H := by
    by_contra hno
    let m : Site → ℤ := mask H (0,1)
    let w : ℤ → ℤ := fun j => m (0,j)
    have hneg : ((0,-1) : Site) ∉ H := by
      intro h
      have hpos : ((0,1) : Site) ∈ H := by
        have hh := H.neg_mem h
        simpa using hh
      exact hno hpos
    have hw0 : w 0 = 0 := by
      dsimp [w,m]
      unfold mask
      have he : ((0,0) : Site) - (0,1) = (0,-1) := by decide
      rw [he]
      simp [hneg]
    have hw1 : w 1 = 1 := by
      dsimp [w,m]
      unfold mask
      have he : ((0,1) : Site) - (0,1) = (0,0) := by decide
      rw [he]
      have hz : ((0,0) : Site) ∈ H := by
        change (0 : Site) ∈ H
        exact H.zero_mem
      simp [hz]
    have hwneg (j : ℤ) : 0 ≤ w j := mask_nonneg H (0,1) (0,j)
    have hwle (j : ℤ) : w j ≤ 1 := mask_le_one H (0,1) (0,j)
    have hD : (∑ x ∈ B, D x * m x) =
        1799760018 * w 0 + 119988 * (w (-1) + w 1) + 3 * (w (-2) + w 2) := by
      calc
        _ = ∑ x ∈ B, D x * w x.2 := by
          apply Finset.sum_congr rfl
          intro x hx
          exact congrArg (D x * ·) (hmrow (0,1) x)
        _ = _ := by
          rw [show B = insert (0 : Site) offSites by rfl]
          rw [Finset.sum_insert not_mem_off_zero]
          rw [sum_offSites_explicit]
          simp [D, d0, di, offTable, offSites]
          ring_nf
    have hN : (∑ x ∈ numSites, ni x * m x) =
        799920000 * w 0 + 40000 * (w (-1) + w 1) := by
      calc
        _ = ∑ x ∈ numSites, ni x * w x.2 := by
          apply Finset.sum_congr rfl
          intro x hx
          exact congrArg (ni x * ·) (hmrow (0,1) x)
        _ = _ := by
          rw [sum_numSites_explicit]
          simp [ni, numTable, numSites]
          ring_nf
    have h : 9 * (∑ x ∈ numSites, ni x * m x) = 4 * (∑ x ∈ B, D x * m x) := hmass (0,1)
    rw [hD,hN,hw0,hw1] at h
    have h1 := hwneg (-1)
    have h2 := hwneg (-2)
    have h3 := hwneg 2
    have h4 := hwle (-1)
    have h5 := hwle (-2)
    have h6 := hwle 2
    omega
  apply top_unique
  intro x hx
  have h := H.zsmul_mem hsecond x.2
  have h' := H.add_mem (hhorizontal x.1) h
  simpa using h'

/-- Algebraic connectivity: the additive subgroup generated by all nonzero
hoppings is all of Z² (Hermitian hopping gives an undirected connected graph). -/
theorem support_generates (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ)) :
    AddSubgroup.closure {x | t x ≠ 0} = ⊤ := by
  apply subgroup_full t ht hker
  intro x hx
  exact AddSubgroup.subset_closure hx

/-- Connect the split denominator equation in the constructed witness to the
    finite full-denominator sum used in the connectivity proof. -/
lemma full_denominator (t : Site → ℂ)
    (hker : ∀ x, (d0 : ℂ) * t x +
      (∑ b ∈ offSites, (di b : ℂ) * t (x-b)) = (ni x : ℂ)) :
    ∀ x, ∑ b ∈ B, (D b : ℂ) * t (x-b) = (ni x : ℂ) := by
  intro x
  unfold B
  rw [Finset.sum_insert not_mem_off_zero]
  have hh : (∑ b ∈ offSites, (D b : ℂ) * t (x-b)) =
      ∑ b ∈ offSites, (di b : ℂ) * t (x-b) := by
    apply Finset.sum_congr rfl
    intro b hb
    have hne : b ≠ 0 := by
      intro he
      exact not_mem_off_zero (he ▸ hb)
    simp [D, hne]
  rw [hh]
  simp only [D, if_pos rfl, sub_zero]
  exact hker x

theorem denominator_support_generates (t : Site → ℂ)
    (ht : Summable (fun x => ‖t x‖))
    (hker : ∀ x, (d0 : ℂ) * t x +
      (∑ b ∈ offSites, (di b : ℂ) * t (x-b)) = (ni x : ℂ)) :
    AddSubgroup.closure {x | t x ≠ 0} = ⊤ :=
  support_generates t ht (full_denominator t hker)

#print axioms CLSConnectivity.denominator_support_generates
#print axioms CLSConnectivity.masked_mass
#print axioms CLSConnectivity.mask_equation
#print axioms CLSConnectivity.subgroup_full
#print axioms CLSConnectivity.support_generates
end CLSConnectivity
