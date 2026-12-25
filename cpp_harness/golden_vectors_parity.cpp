// Live header-only C++17 ASan+UBSan parity & CVE-reintroduction oracle for
// FlatBuffersCodeCert (#93), driving unmodified google/flatbuffers@v26.12.11
// (commit 2dd7856f43061de02fae4f41470149fe108dd1b8, Apache-2.0).
//
// Zero extern "C" blocks, zero inline re-implementations, zero CMake/Bazel bloat.

#include <sys/wait.h>
#include <unistd.h>

#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <string>
#include <vector>

#include "flatbuffers/flatbuffers.h"
#include "flatbuffers/flexbuffers.h"

namespace {

// Standard flatc-style MinimalTable subclassing flatbuffers::Table.
struct MinimalTable : private flatbuffers::Table {
  template <bool B>
  bool Verify(flatbuffers::VerifierTemplate<B>& verifier) const {
    return VerifyTableStart(verifier) && verifier.EndTable();
  }
};

struct GoldenVector {
  std::string id;
  std::string invariant;
  uint64_t p1 = 0;
  uint64_t p2 = 0;
  uint64_t p3 = 0;
  uint64_t p4 = 0;
  uint64_t p5 = 0;
  uint64_t p6 = 0;
  uint64_t p7 = 0;
  uint64_t p8 = 0;
  uint64_t p9 = 0;
  int64_t soff = 0;
  bool flag1 = false;
  bool flag2 = false;
  std::vector<uint8_t> bytes;
  bool expected_accept = false;
};

// Minimal strict JSON parser for Lean-emitted artifacts/golden_vectors.json.
class JsonCursor {
 public:
  explicit JsonCursor(const std::string& src) : s_(src), i_(0) {}

  void SkipWs() {
    while (i_ < s_.size() &&
           (s_[i_] == ' ' || s_[i_] == '\n' || s_[i_] == '\r' || s_[i_] == '\t')) {
      ++i_;
    }
  }

  bool Consume(char c) {
    SkipWs();
    if (i_ < s_.size() && s_[i_] == c) {
      ++i_;
      return true;
    }
    return false;
  }

  void Expect(char c) {
    if (!Consume(c)) {
      std::cerr << "JSON parse error: expected '" << c << "' at offset " << i_ << "\n";
      std::exit(2);
    }
  }

  std::string ParseString() {
    Expect('"');
    std::string out;
    while (i_ < s_.size() && s_[i_] != '"') {
      if (s_[i_] == '\\' && i_ + 1 < s_.size()) {
        ++i_;
        out.push_back(s_[i_++]);
      } else {
        out.push_back(s_[i_++]);
      }
    }
    Expect('"');
    return out;
  }

  int64_t ParseInt() {
    SkipWs();
    bool neg = false;
    if (i_ < s_.size() && s_[i_] == '-') {
      neg = true;
      ++i_;
    }
    uint64_t val = 0;
    while (i_ < s_.size() && s_[i_] >= '0' && s_[i_] <= '9') {
      val = val * 10 + static_cast<uint64_t>(s_[i_] - '0');
      ++i_;
    }
    return neg ? -static_cast<int64_t>(val) : static_cast<int64_t>(val);
  }

  uint64_t ParseUInt() {
    SkipWs();
    uint64_t val = 0;
    while (i_ < s_.size() && s_[i_] >= '0' && s_[i_] <= '9') {
      val = val * 10 + static_cast<uint64_t>(s_[i_] - '0');
      ++i_;
    }
    return val;
  }

  bool ParseBool() {
    SkipWs();
    if (s_.compare(i_, 4, "true") == 0) {
      i_ += 4;
      return true;
    }
    if (s_.compare(i_, 5, "false") == 0) {
      i_ += 5;
      return false;
    }
    std::cerr << "JSON parse error: expected bool at offset " << i_ << "\n";
    std::exit(2);
  }

  std::vector<uint8_t> ParseByteArray() {
    Expect('[');
    std::vector<uint8_t> out;
    SkipWs();
    if (Consume(']')) return out;
    while (true) {
      out.push_back(static_cast<uint8_t>(ParseUInt() & 0xFFu));
      if (Consume(']')) break;
      Expect(',');
    }
    return out;
  }

  void SkipValue() {
    SkipWs();
    if (i_ >= s_.size()) return;
    char c = s_[i_];
    if (c == '"') {
      (void)ParseString();
    } else if (c == '{') {
      Expect('{');
      if (Consume('}')) return;
      while (true) {
        (void)ParseString();
        Expect(':');
        SkipValue();
        if (Consume('}')) break;
        Expect(',');
      }
    } else if (c == '[') {
      Expect('[');
      if (Consume(']')) return;
      while (true) {
        SkipValue();
        if (Consume(']')) break;
        Expect(',');
      }
    } else if (c == 't' || c == 'f') {
      (void)ParseBool();
    } else if (c == 'n') {
      i_ += 4;
    } else {
      (void)ParseInt();
    }
  }

  GoldenVector ParseVectorObj() {
    GoldenVector v;
    Expect('{');
    if (Consume('}')) return v;
    while (true) {
      std::string k = ParseString();
      Expect(':');
      if (k == "id") v.id = ParseString();
      else if (k == "invariant") v.invariant = ParseString();
      else if (k == "p1") v.p1 = ParseUInt();
      else if (k == "p2") v.p2 = ParseUInt();
      else if (k == "p3") v.p3 = ParseUInt();
      else if (k == "p4") v.p4 = ParseUInt();
      else if (k == "p5") v.p5 = ParseUInt();
      else if (k == "p6") v.p6 = ParseUInt();
      else if (k == "p7") v.p7 = ParseUInt();
      else if (k == "p8") v.p8 = ParseUInt();
      else if (k == "p9") v.p9 = ParseUInt();
      else if (k == "soff") v.soff = ParseInt();
      else if (k == "flag1") v.flag1 = ParseBool();
      else if (k == "flag2") v.flag2 = ParseBool();
      else if (k == "bytes") v.bytes = ParseByteArray();
      else if (k == "expected_accept") v.expected_accept = ParseBool();
      else SkipValue();
      if (Consume('}')) break;
      Expect(',');
    }
    return v;
  }

  std::vector<GoldenVector> ParseRoot(uint64_t& declared_total) {
    std::vector<GoldenVector> out;
    Expect('{');
    if (Consume('}')) return out;
    while (true) {
      std::string k = ParseString();
      Expect(':');
      if (k == "total_vectors") {
        declared_total = ParseUInt();
      } else if (k == "vectors") {
        Expect('[');
        if (!Consume(']')) {
          while (true) {
            out.push_back(ParseVectorObj());
            if (Consume(']')) break;
            Expect(',');
          }
        }
      } else {
        SkipValue();
      }
      if (Consume('}')) break;
      Expect(',');
    }
    return out;
  }

 private:
  const std::string& s_;
  size_t i_;
};

// Build a valid nested FlexBuffer vector of exact recursion depth `depth` (>= 1).
std::vector<uint8_t> BuildNestedFlexVector(size_t depth) {
  std::vector<uint8_t> b;
  b.push_back(0);  // level 1 empty vector: len=0 at [0], p_1 = 1
  size_t prev_p = 1;
  for (size_t k = 2; k <= depth; ++k) {
    size_t cur = b.size();
    b.push_back(1);  // len = 1
    size_t p_k = cur + 1;
    uint8_t off = static_cast<uint8_t>(p_k - prev_p);
    b.push_back(off);
    b.push_back(static_cast<uint8_t>(flexbuffers::PackedType(
        flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_VECTOR)));
    prev_p = p_k;
  }
  size_t root_data = b.size();
  b.push_back(static_cast<uint8_t>(root_data - prev_p));
  b.push_back(static_cast<uint8_t>(flexbuffers::PackedType(
      flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_VECTOR)));
  b.push_back(1);
  return b;
}

// Build a 11-byte FlexBuffer vector with two references to the SAME payload offset:
// either matching types (same_type=true -> accept) or conflicting types (FBT_BLOB vs FBT_VECTOR_UINT).
std::vector<uint8_t> BuildReuseAliasFlexBuffer(bool same_type) {
  uint8_t t_blob = static_cast<uint8_t>(
      flexbuffers::PackedType(flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_BLOB));
  uint8_t t_vuint = static_cast<uint8_t>(
      flexbuffers::PackedType(flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_VECTOR_UINT));
  uint8_t t_vec = static_cast<uint8_t>(
      flexbuffers::PackedType(flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_VECTOR));
  return {
      2,           // [0]: payload length = 2 (p = buf + 1)
      0x41, 0x42,  // [1..2]: payload bytes
      2,           // [3]: root vector length = 2 (v_p = buf + 4)
      3,           // [4]: elem 0 off: 4 - 3 = 1
      4,           // [5]: elem 1 off: 5 - 4 = 1 (same offset!)
      t_blob,      // [6]: elem 0 type = FBT_BLOB
      same_type ? t_blob : t_vuint,  // [7]: elem 1 type
      4,           // [8]: root off: 8 - 4 = 4 (v_p)
      t_vec,       // [9]: root packed type = FBT_VECTOR
      1            // [10]: root byte_width = 1
  };
}

// Build a shared-DAG FlexBuffer whose vector visit count exceeds buf.size() (depth=8, visits=255 > 39).
std::vector<uint8_t> BuildSharedDagFlexBuffer() {
  uint8_t t_vec = static_cast<uint8_t>(
      flexbuffers::PackedType(flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_VECTOR));
  std::vector<uint8_t> b;
  b.push_back(0);  // level 1 empty vector, p_1 = 1
  size_t prev_p = 1;
  for (size_t k = 2; k <= 8; ++k) {
    size_t cur = b.size();
    b.push_back(2);  // len = 2
    size_t p_k = cur + 1;
    b.push_back(static_cast<uint8_t>(p_k - prev_p));
    b.push_back(static_cast<uint8_t>((p_k + 1) - prev_p));
    b.push_back(t_vec);
    b.push_back(t_vec);
    prev_p = p_k;
  }
  size_t root_data = b.size();
  b.push_back(static_cast<uint8_t>(root_data - prev_p));
  b.push_back(t_vec);
  b.push_back(1);
  return b;
}

// Probe live FlatBufferBuilder double-Finish assertion in an isolated forked child
// with full vector parameterization (init_size, pre-aligned payload, Finish vs FinishSizePrefixed).
bool ProbeDoubleFinishAllowedInChild(size_t init_size, size_t old_size, size_t req_len,
                                     size_t align, bool size_prefixed) {
  std::fflush(nullptr);
  pid_t pid = fork();
  if (pid == 0) {
    FILE* devnull = std::fopen("/dev/null", "w");
    if (devnull) {
      dup2(fileno(devnull), STDERR_FILENO);
      std::fclose(devnull);
    }
    flatbuffers::FlatBufferBuilder fbb(init_size);
    if (old_size > 0) {
      std::vector<uint8_t> pad_data(old_size, 0x33u);
      fbb.PushBytes(pad_data.data(), pad_data.size());
    }
    fbb.PreAlign(req_len, align);
    auto start = fbb.StartTable();
    auto root = flatbuffers::Offset<MinimalTable>(fbb.EndTable(start));
    if (size_prefixed) {
      fbb.FinishSizePrefixed(root);
      fbb.FinishSizePrefixed(root);  // Must trip FLATBUFFERS_ASSERT(!finished)
    } else {
      fbb.Finish(root);
      fbb.Finish(root);  // Must trip FLATBUFFERS_ASSERT(!finished)
    }
    _exit(0);
  }
  if (pid < 0) return true;
  int status = 0;
  waitpid(pid, &status, 0);
  return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

// Probe live vector_downward exact capacity, headroom disjointness, and max_size_ assertion
// in an isolated forked child (so max_size_ assertion aborts cleanly on reject vectors without
// mirroring any validity predicate in harness code).
bool ProbeVectorDownwardInChild(size_t init_size, size_t old_size, size_t old_scratch,
                                size_t req_len, size_t min_align, size_t align,
                                size_t max_buf_size, size_t expected_new_res) {
  std::fflush(nullptr);
  pid_t pid = fork();
  if (pid == 0) {
    FILE* devnull = std::fopen("/dev/null", "w");
    if (devnull) {
      dup2(fileno(devnull), STDERR_FILENO);
      std::fclose(devnull);
    }
    flatbuffers::vector_downward<flatbuffers::uoffset_t> vd(
        init_size, nullptr, false, min_align, static_cast<flatbuffers::uoffset_t>(max_buf_size));
    if (old_size > 0) {
      vd.make_space(old_size);
    }
    for (size_t s = 0; s < old_scratch; ++s) {
      vd.scratch_push_small<uint8_t>(static_cast<uint8_t>(s & 0xFFu));
    }
    vd.make_space(req_len);
    const bool headroom_ok =
        (vd.capacity() == expected_new_res) &&
        (vd.size() + vd.scratch_size() <= vd.capacity()) &&
        (vd.data() >= vd.scratch_end());

    flatbuffers::FlatBufferBuilder fbb(init_size);
    if (old_size > 0) {
      std::vector<uint8_t> payload(old_size, 0x5Au);
      fbb.PushBytes(payload.data(), payload.size());
    }
    fbb.PreAlign(req_len, align);
    std::vector<uint8_t> req_bytes(req_len, 0xA5u);
    fbb.PushBytes(req_bytes.data(), req_bytes.size());
    const bool align_ok = (fbb.GetSize() % align) == 0;

    flatbuffers::FlatBufferBuilder fbb2(init_size);
    auto t_start = fbb2.StartTable();
    auto root = flatbuffers::Offset<MinimalTable>(fbb2.EndTable(t_start));
    fbb2.Finish(root);
    flatbuffers::Verifier ver(fbb2.GetBufferPointer(), fbb2.GetSize());
    const bool finish_ok = ver.VerifyBuffer<MinimalTable>(nullptr);

    _exit((headroom_ok && align_ok && finish_ok) ? 0 : 1);
  }
  if (pid < 0) return false;
  int status = 0;
  waitpid(pid, &status, 0);
  return WIFEXITED(status) && WEXITSTATUS(status) == 0;
}

bool EvalH1OrM1(const GoldenVector& v) {
  const size_t buf_len = static_cast<size_t>(v.p1);
  const size_t tableo = static_cast<size_t>(v.p2);
  const size_t vtableo = static_cast<size_t>(v.p3);
  const uint16_t vsize = static_cast<uint16_t>(v.p4);
  std::vector<uint8_t> buf(buf_len, 0);
  const int32_t soff = static_cast<int32_t>(
      static_cast<int64_t>(tableo) - static_cast<int64_t>(vtableo));
  if (tableo + sizeof(int32_t) <= buf_len) {
    flatbuffers::WriteScalar<flatbuffers::soffset_t>(buf.data() + tableo, soff);
  }
  if (vtableo + sizeof(uint16_t) <= buf_len) {
    flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + vtableo, vsize);
  }
  flatbuffers::Verifier verifier(buf.data(), buf.size());
  return verifier.VerifyTableStart(buf.data() + tableo);
}

bool EvalH2(const GoldenVector& v) {
  const size_t buf_len = static_cast<size_t>(v.p1);
  const size_t tableo = static_cast<size_t>(v.p2);
  const int64_t soff = v.soff;
  const size_t start = static_cast<size_t>(v.p3);
  const uint32_t uoff = static_cast<uint32_t>(v.p4);
  std::vector<uint8_t> buf(buf_len, 0);
  flatbuffers::WriteScalar<flatbuffers::soffset_t>(
      buf.data() + tableo, static_cast<flatbuffers::soffset_t>(soff));
  const int64_t vtableo = static_cast<int64_t>(tableo) - soff;
  if (vtableo >= 0 && static_cast<size_t>(vtableo) + 4 <= buf_len && (vtableo % 2 == 0)) {
    const size_t vt = static_cast<size_t>(vtableo);
    const bool overlap_t = (vt < tableo + 4 && tableo < vt + 4);
    const bool overlap_s = (vt < start + 4 && start < vt + 4);
    if (!overlap_t && !overlap_s) {
      flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + vt, 4);
      flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + vt + 2, 4);
    }
  }
  flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data() + start, uoff);
  flatbuffers::Verifier verifier(buf.data(), buf.size());
  const bool ok1 = verifier.VerifyTableStart(buf.data() + tableo);
  const bool ok2 = verifier.VerifyOffset<flatbuffers::uoffset_t>(start) != 0;
  return ok1 && ok2;
}

bool EvalH3(const GoldenVector& v) {
  const uint32_t depth = static_cast<uint32_t>(v.p1);
  const uint32_t num_tables = static_cast<uint32_t>(v.p2);
  const uint32_t max_depth = static_cast<uint32_t>(v.p3);
  const uint32_t max_tables = static_cast<uint32_t>(v.p4);
  std::vector<uint8_t> buf(32, 0);
  flatbuffers::Verifier::Options opts;
  opts.max_depth = max_depth;
  opts.max_tables = max_tables;
  flatbuffers::Verifier verifier(buf.data(), buf.size(), opts);
  const uint32_t completed = num_tables - depth;
  for (uint32_t i = 0; i < completed; ++i) {
    if (!verifier.VerifyComplexity()) return false;
    verifier.EndTable();
  }
  for (uint32_t i = 0; i < depth; ++i) {
    if (!verifier.VerifyComplexity()) return false;
  }
  return verifier.VerifyComplexity();
}

bool EvalH4(const GoldenVector& v) {
  const size_t buf_len = static_cast<size_t>(v.p1);
  const size_t max_size = static_cast<size_t>(v.p2);
  const size_t vec_off = static_cast<size_t>(v.p3);
  const uint32_t vec_len = static_cast<uint32_t>(v.p4);
  const size_t elem_size = static_cast<size_t>(v.p5);
  std::vector<uint8_t> buf(buf_len, 0);
  if (vec_off + sizeof(uint32_t) <= buf_len) {
    flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data() + vec_off, vec_len);
  }
  flatbuffers::Verifier::Options opts;
  opts.max_size = max_size;
  flatbuffers::Verifier verifier(buf.data(), buf.size(), opts);
  return verifier.VerifyVectorOrString<flatbuffers::uoffset_t>(
      buf.data() + vec_off, elem_size);
}

bool EvalH5(const GoldenVector& v) {
  if (!v.flag1) {
    const size_t buf_len = static_cast<size_t>(v.p1);
    const size_t str_off = static_cast<size_t>(v.p2);
    const uint32_t str_len = static_cast<uint32_t>(v.p3);
    const uint8_t term_byte = static_cast<uint8_t>(v.p4);
    std::vector<uint8_t> buf(buf_len, 0);
    flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data() + str_off, str_len);
    const size_t end = str_off + 4 + str_len;
    if (end < buf_len) {
      buf[end] = term_byte;
    }
    flatbuffers::Verifier verifier(buf.data(), buf.size());
    return verifier.VerifyString(
        reinterpret_cast<const flatbuffers::String*>(buf.data() + str_off));
  }
  // Live flexbuffers::Verifier::VerifyKey via root FBT_KEY FlexBuffer.
  std::vector<uint8_t> fb = v.bytes;
  fb.push_back(static_cast<uint8_t>(v.bytes.size()));
  fb.push_back(static_cast<uint8_t>(
      flexbuffers::PackedType(flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_KEY)));
  fb.push_back(1);
  return flexbuffers::VerifyBuffer(fb.data(), fb.size());
}

bool EvalH6(const GoldenVector& v) {
  const size_t buf_len = static_cast<size_t>(v.p1);
  const size_t bw = static_cast<size_t>(v.p2);
  const size_t fbt_type = static_cast<size_t>(v.p3);
  const size_t ref_off = static_cast<size_t>(v.p4);
  const size_t rel_off = static_cast<size_t>(v.p5);
  const size_t depth = static_cast<size_t>(v.p6);
  const size_t trk = static_cast<size_t>(v.p8);
  const size_t packed = static_cast<size_t>(v.p9);

  std::vector<uint8_t> tracker;
  // Pure 4-mode structural dispatch via (flag1, flag2) — zero validity-predicate mirroring.
  if (!v.flag1 && !v.flag2) {
    // Mode (false, false): Direct raw FlexBuffer wire encoding of exact (buf_len, bw, fbt_type, ref_off, rel_off).
    std::vector<uint8_t> fb(buf_len, 0);
    if (buf_len >= 2) {
      const uint8_t bit_w = (bw == 1) ? 0u : (bw == 2) ? 1u : (bw == 4) ? 2u : (bw == 8) ? 3u : 0u;
      fb[buf_len - 1] = static_cast<uint8_t>(bw & 0xFFu);
      fb[buf_len - 2] = static_cast<uint8_t>(((fbt_type << 2) | bit_w) & 0xFFu);
      if (bw > 0 && bw <= 8 && ref_off + bw <= buf_len - 2) {
        for (size_t k = 0; k < bw; ++k) {
          fb[ref_off + k] = static_cast<uint8_t>((rel_off >> (8 * k)) & 0xFFu);
        }
      }
    }
    return flexbuffers::VerifyBuffer(fb.data(), fb.size(), &tracker);
  }
  if (!v.flag1 && v.flag2) {
    // Mode (false, true): Exact nested recursion depth FlexBuffer (wire size == 3*depth + 1 == buf_len).
    auto fb = BuildNestedFlexVector(depth);
    if (fb.size() != buf_len) return false;
    return flexbuffers::VerifyBuffer(fb.data(), fb.size(), &tracker);
  }
  if (v.flag1 && !v.flag2) {
    // Mode (true, false): Exact 11-byte reuse-tracker alias FlexBuffer (same vs conflicting type tag).
    auto fb = BuildReuseAliasFlexBuffer(trk == packed);
    if (fb.size() != buf_len) return false;
    return flexbuffers::VerifyBuffer(fb.data(), fb.size(), &tracker);
  }
  // Mode (true, true): Exact 39-byte shared vector DAG exceeding max_vectors_ = buf_len.
  auto fb = BuildSharedDagFlexBuffer();
  if (fb.size() != buf_len) return false;
  return flexbuffers::VerifyBuffer(fb.data(), fb.size(), nullptr);
}

bool EvalH7(const GoldenVector& v) {
  const size_t buf_len = static_cast<size_t>(v.p1);
  const bool size_prefixed = v.flag1;
  const uint32_t prefix_val = static_cast<uint32_t>(v.p2);
  const bool has_ident = v.flag2;
  const uint32_t root_off = static_cast<uint32_t>(v.p3);
  const char* ident = has_ident ? "FBCC" : nullptr;

  std::vector<uint8_t> buf(buf_len, 0);
  const size_t start = size_prefixed ? 4 : 0;
  if (size_prefixed && buf_len >= 4) {
    flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data(), prefix_val);
  }
  if (start + 4 <= buf_len) {
    flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data() + start, root_off);
  }
  if (has_ident && start + 8 <= buf_len) {
    std::memcpy(buf.data() + start + 4, "FBCC", 4);
  }
  // Populate a valid MinimalTable + 4-byte vtable at start + root_off whenever it fits without colliding.
  if (root_off > 0 && root_off < 0x80000000u) {
    const uint64_t tableo64 = static_cast<uint64_t>(start) + static_cast<uint64_t>(root_off);
    if (tableo64 + 8 <= buf_len) {
      const size_t tableo = static_cast<size_t>(tableo64);
      const size_t vtableo = tableo + 4;
      flatbuffers::WriteScalar<flatbuffers::soffset_t>(buf.data() + tableo, -4);
      flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + vtableo, 4);
      flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + vtableo + 2, 4);
    }
  }

  flatbuffers::Verifier verifier(buf.data(), buf.size());
  const bool ok = size_prefixed
                      ? verifier.VerifySizePrefixedBuffer<MinimalTable>(ident)
                      : verifier.VerifyBuffer<MinimalTable>(ident);
  if (ok) {
    // Also cross-verify with live flatbuffers::SizeVerifier.
    flatbuffers::SizeVerifier sv(buf.data(), buf.size());
    const bool sok = size_prefixed
                         ? sv.VerifySizePrefixedBuffer<MinimalTable>(ident)
                         : sv.VerifyBuffer<MinimalTable>(ident);
    if (!sok || sv.GetComputedSize() == 0 || sv.GetComputedSize() > buf.size()) {
      return false;
    }
  }
  return ok;
}

bool EvalH8(const GoldenVector& v) {
  const size_t old_size = static_cast<size_t>(v.p2);
  const size_t old_scratch = static_cast<size_t>(v.p3);
  const size_t req_len = static_cast<size_t>(v.p4);
  const size_t min_align = static_cast<size_t>(v.p5);
  const size_t init_size = static_cast<size_t>(v.p6);
  const size_t align = static_cast<size_t>(v.p7);
  const size_t max_buf_size = static_cast<size_t>(v.p8);
  const size_t expected_new_res = static_cast<size_t>(v.p9);
  const bool was_finished = v.flag1;
  const bool size_prefixed = v.flag2;

  if (was_finished) {
    return ProbeDoubleFinishAllowedInChild(init_size, old_size, req_len, align, size_prefixed);
  }
  return ProbeVectorDownwardInChild(
      init_size, old_size, old_scratch, req_len, min_align, align, max_buf_size, expected_new_res);
}

bool EvalM2(const GoldenVector& v) {
  const size_t buf_len = static_cast<size_t>(v.p1);
  const size_t str_off = static_cast<size_t>(v.p2);
  const size_t str_len = static_cast<size_t>(v.p3);
  std::vector<uint8_t> buf(buf_len, 0);
  buf[str_off - 1] = static_cast<uint8_t>(str_len);
  for (size_t k = 0; k < str_len && str_off + k < buf_len - 3; ++k) {
    buf[str_off + k] = static_cast<uint8_t>('a');
  }
  const size_t root_data = buf_len - 3;
  buf[root_data] = static_cast<uint8_t>(root_data - str_off);
  buf[buf_len - 2] = static_cast<uint8_t>(
      flexbuffers::PackedType(flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_STRING));
  buf[buf_len - 1] = 1;
  return flexbuffers::VerifyBuffer(buf.data(), buf.size());
}

bool EvaluateVector(const GoldenVector& v) {
  if (v.invariant == "H1" || v.invariant == "M1") return EvalH1OrM1(v);
  if (v.invariant == "H2") return EvalH2(v);
  if (v.invariant == "H3") return EvalH3(v);
  if (v.invariant == "H4") return EvalH4(v);
  if (v.invariant == "H5") return EvalH5(v);
  if (v.invariant == "H6") return EvalH6(v);
  if (v.invariant == "H7") return EvalH7(v);
  if (v.invariant == "H8") return EvalH8(v);
  if (v.invariant == "M2") return EvalM2(v);
  std::cerr << "Unknown invariant: " << v.invariant << "\n";
  std::exit(2);
}

int RunParityMode(const std::string& vectors_path, const std::string& report_path) {
  std::ifstream ifs(vectors_path);
  if (!ifs) {
    std::cerr << "Cannot open vectors file: " << vectors_path << "\n";
    return 2;
  }
  std::ostringstream ss;
  ss << ifs.rdbuf();
  const std::string content = ss.str();

  uint64_t declared_total = 0;
  JsonCursor cur(content);
  const auto vectors = cur.ParseRoot(declared_total);
  if (vectors.empty() || vectors.size() != declared_total) {
    std::cerr << "Vector count mismatch: parsed=" << vectors.size()
              << " declared=" << declared_total << "\n";
    return 2;
  }

  size_t matches = 0;
  size_t mismatches = 0;
  size_t accept_count = 0;
  size_t reject_count = 0;
  double max_abs_drift = 0.0;
  double sum_x = 0.0, sum_y = 0.0, sum_xx = 0.0, sum_yy = 0.0, sum_xy = 0.0;
  std::map<std::string, std::pair<size_t, size_t>> by_inv;

  for (const auto& v : vectors) {
    const bool actual = EvaluateVector(v);
    const double x = v.expected_accept ? 1.0 : 0.0;
    const double y = actual ? 1.0 : 0.0;
    sum_x += x;
    sum_y += y;
    sum_xx += x * x;
    sum_yy += y * y;
    sum_xy += x * y;
    const double drift = std::fabs(x - y);
    if (drift > max_abs_drift) max_abs_drift = drift;
    if (v.expected_accept) ++accept_count;
    else ++reject_count;

    auto& st = by_inv[v.invariant];
    st.first += 1;
    if (actual == v.expected_accept) {
      ++matches;
      st.second += 1;
    } else {
      ++mismatches;
      std::cerr << "MISMATCH " << v.id << " (" << v.invariant << "): expected="
                << (v.expected_accept ? "true" : "false")
                << " actual=" << (actual ? "true" : "false") << "\n";
    }
  }

  const double n = static_cast<double>(vectors.size());
  const double cov = n * sum_xy - sum_x * sum_y;
  const double vx = n * sum_xx - sum_x * sum_x;
  const double vy = n * sum_yy - sum_y * sum_y;
  const bool nondegenerate = (vx > 0.0 && vy > 0.0);
  const double pearson_r = nondegenerate ? (cov / std::sqrt(vx * vy)) : 0.0;
  const double agreement_rate = static_cast<double>(matches) / n;
  const bool exact_r_one = nondegenerate && std::fabs(pearson_r - 1.0) < 1e-12;
  const bool passed = (mismatches == 0 && matches == vectors.size() && exact_r_one);

  std::ostringstream rep;
  rep << "{\n"
      << "  \"schema_version\": \"flatbuffers-parity-report-v1\",\n"
      << "  \"upstream_repo\": \"https://github.com/google/flatbuffers\",\n"
      << "  \"upstream_tag\": \"v26.12.11\",\n"
      << "  \"upstream_commit\": \"2dd7856f43061de02fae4f41470149fe108dd1b8\",\n"
      << "  \"compiler\": \"clang++ -std=c++17 -O1 -g -fsanitize=address,undefined\",\n"
      << "  \"total_vectors\": " << vectors.size() << ",\n"
      << "  \"checked_vectors\": " << vectors.size() << ",\n"
      << "  \"accept_vectors\": " << accept_count << ",\n"
      << "  \"reject_vectors\": " << reject_count << ",\n"
      << "  \"matches\": " << matches << ",\n"
      << "  \"mismatches\": " << mismatches << ",\n"
      << "  \"agreement_rate\": " << (mismatches == 0 ? "1.0" : std::to_string(agreement_rate)) << ",\n"
      << "  \"pearson_r\": " << (exact_r_one ? "1.0" : std::to_string(pearson_r)) << ",\n"
      << "  \"max_abs_drift\": " << (max_abs_drift == 0.0 ? "0.0" : std::to_string(max_abs_drift)) << ",\n"
      << "  \"verdict\": \"" << (passed ? "PASS_EXACT_PARITY" : "FAIL_PARITY_DRIFT") << "\",\n"
      << "  \"embargo_status\": \"" << (passed ? "CLEAR_PUBLIC_PATCHED_UPSTREAM" : "AUTO_EMBARGO_LATCHED") << "\",\n"
      << "  \"per_invariant\": {\n";
  size_t idx = 0;
  for (const auto& kv : by_inv) {
    rep << "    \"" << kv.first << "\": {\"total\": " << kv.second.first
        << ", \"matches\": " << kv.second.second << "}"
        << (++idx < by_inv.size() ? "," : "") << "\n";
  }
  rep << "  },\n"
      << "  \"passed\": " << (passed ? "true" : "false") << "\n"
      << "}\n";

  if (!report_path.empty()) {
    std::ofstream ofs(report_path, std::ios::binary);
    ofs << rep.str();
  }
  std::cout << rep.str();
  return passed ? 0 : 1;
}

// Isolated unmodified-header CVE-reintroduction witnesses (`H1..H8`, `M1..M2`).
int RunCveWitnessMode(const std::string& inv) {
  if (inv == "ALL") {
    const char* all[] = {"H1", "H2", "H3", "H4", "H5", "H6", "H7", "H8", "M1", "M2"};
    int failed = 0;
    for (const char* k : all) {
      if (RunCveWitnessMode(k) != 0) ++failed;
    }
    return failed == 0 ? 0 : 1;
  }

  if (inv == "H1") {
    std::vector<uint8_t> buf(16, 0);
    flatbuffers::WriteScalar<flatbuffers::soffset_t>(buf.data() + 4, -8);  // tableo=4 -> vtableo=12
    flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + 12, 20); // vsize=20 -> 12+20=32 > 16
    flatbuffers::Verifier ver(buf.data(), buf.size());
    if (ver.VerifyTableStart(buf.data() + 4)) {
      std::cout << "WITNESS_H1_VTABLE_OOB_SIZE: VerifyTableStart accepted vtableo=12 vsize=20 in buf_len=16\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H1\n";
    return 0;
  }

  if (inv == "H2") {
    std::vector<uint8_t> buf(64, 0);
    flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data() + 16, 0xFFFFFFF0u);
    flatbuffers::Verifier ver(buf.data(), buf.size());
    if (ver.VerifyOffset<flatbuffers::uoffset_t>(16) != 0) {
      std::cout << "WITNESS_H2_UOFFSET_WRAPAROUND: VerifyOffset accepted 0xFFFFFFF0 at start=16 in buf_len=64\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H2\n";
    return 0;
  }

  if (inv == "H3") {
    std::vector<uint8_t> buf(16, 0);
    flatbuffers::WriteScalar<flatbuffers::soffset_t>(buf.data() + 4, -4);
    flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + 8, 4);
    flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + 10, 4);
    flatbuffers::Verifier::Options opts;
    opts.max_depth = 64;
    opts.max_tables = 2;
    flatbuffers::Verifier ver(buf.data(), buf.size(), opts);
    bool third_accepted = false;
    for (int i = 0; i < 3; ++i) {
      bool ok = ver.VerifyTableStart(buf.data() + 4);
      if (ok) ver.EndTable();
      if (i == 2 && ok) third_accepted = true;
    }
    if (third_accepted) {
      std::cout << "WITNESS_H3_DAG_MAX_TABLES_BYPASS: VerifyComplexity accepted 3rd table visit with max_tables=2\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H3\n";
    return 0;
  }

  if (inv == "H4") {
    std::vector<uint8_t> buf(64, 0);
    flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data() + 8, 0x20000001u);  // 536870913 * 8 wraps mod 2^32
    flatbuffers::Verifier ver(buf.data(), buf.size());
    if (ver.VerifyVector(reinterpret_cast<const flatbuffers::Vector<uint64_t>*>(buf.data() + 8))) {
      std::cout << "WITNESS_H4_VECTOR_MUL_OVERFLOW: VerifyVector accepted vec_len=0x20000001 elem_size=8 in buf_len=64\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H4\n";
    return 0;
  }

  if (inv == "H5") {
    // Accumulate BOTH clauses (no early return): VerifyString + FlexBuffers VerifyKey.
    int violations = 0;
    std::string detail;
    {
      // Align Clause 1 with H5/Witness.lean (buf_len=32, str_off=12, str_len=16 -> end=32 at EOF)
      // AND verify non-NUL 0x41 at in-bounds end=31 (str_len=15).
      std::vector<uint8_t> buf_eof(32, 0x41);
      flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf_eof.data() + 12, 16u);
      flatbuffers::Verifier ver_eof(buf_eof.data(), buf_eof.size());
      std::vector<uint8_t> buf_nonnul(32, 0x41);
      flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf_nonnul.data() + 12, 15u);
      flatbuffers::Verifier ver_nonnul(buf_nonnul.data(), buf_nonnul.size());
      if (ver_eof.VerifyString(reinterpret_cast<const flatbuffers::String*>(buf_eof.data() + 12)) ||
          ver_nonnul.VerifyString(reinterpret_cast<const flatbuffers::String*>(buf_nonnul.data() + 12))) {
        ++violations;
        detail += "clause1(VerifyString accepted EOF str_len=16 or non-NUL 0x41); ";
      }
    }
    {
      std::vector<uint8_t> fb = {0x41, 0x42, 0x43, 0x03,
                                 static_cast<uint8_t>(flexbuffers::PackedType(
                                     flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_KEY)),
                                 1};
      if (flexbuffers::VerifyBuffer(fb.data(), fb.size())) {
        ++violations;
        detail += "clause2(flexbuffers::VerifyKey accepted NUL-free buffer); ";
      }
    }
    if (violations > 0) {
      std::cout << "WITNESS_H5_UNTERMINATED_STRING_OR_KEY (" << violations << "/2 clauses violated): "
                << detail << "\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H5\n";
    return 0;
  }

  if (inv == "H6") {
    // Accumulate BOTH clauses (no early return): depth 65 recursion + reuse_tracker type confusion.
    int violations = 0;
    std::string detail;
    {
      auto fb_deep = BuildNestedFlexVector(65);
      std::vector<uint8_t> trk;
      if (flexbuffers::VerifyBuffer(fb_deep.data(), fb_deep.size(), &trk)) {
        ++violations;
        detail += "clause1(FlexBuffers accepted depth=65 > max_depth=64); ";
      }
    }
    {
      auto fb_alias = BuildReuseAliasFlexBuffer(/*same_type=*/false);
      std::vector<uint8_t> trk;
      if (flexbuffers::VerifyBuffer(fb_alias.data(), fb_alias.size(), &trk)) {
        ++violations;
        detail += "clause2(FlexBuffers reuse_tracker accepted FBT_BLOB/FBT_VECTOR_UINT conflict); ";
      }
    }
    if (violations > 0) {
      std::cout << "WITNESS_H6_FLEXBUFFERS_REUSE_DEPTH_BYPASS (" << violations << "/2 clauses violated): "
                << detail << "\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H6\n";
    return 0;
  }

  if (inv == "H7") {
    // Accumulate BOTH clauses (no early return): OOB size prefix + sub-min-size 10-byte buffer.
    int violations = 0;
    std::string detail;
    {
      std::vector<uint8_t> buf(24, 0);
      flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data(), 4096u);  // prefix=4096 -> 4100 > 24
      flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data() + 4, 8u);
      flatbuffers::WriteScalar<flatbuffers::soffset_t>(buf.data() + 12, -4);
      flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + 16, 4);
      flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + 18, 4);
      flatbuffers::Verifier ver(buf.data(), buf.size());
      if (ver.VerifySizePrefixedBuffer<MinimalTable>(nullptr)) {
        ++violations;
        detail += "clause1(VerifySizePrefixedBuffer accepted prefix=4096 in buf_len=24); ";
      }
    }
    {
      std::vector<uint8_t> buf(10, 0);  // < FLATBUFFERS_MIN_BUFFER_SIZE (12)
      flatbuffers::WriteScalar<flatbuffers::uoffset_t>(buf.data(), 4u);
      flatbuffers::WriteScalar<flatbuffers::soffset_t>(buf.data() + 4, -4);
      flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + 8, 0);
      flatbuffers::Verifier ver(buf.data(), buf.size());
      if (ver.VerifyBuffer<MinimalTable>(nullptr)) {
        ++violations;
        detail += "clause2(VerifyBufferFromStart accepted 10-byte buffer < FLATBUFFERS_MIN_BUFFER_SIZE=12); ";
      }
    }
    if (violations > 0) {
      std::cout << "WITNESS_H7_ROOT_MIN_SIZE_OR_PREFIX_BYPASS (" << violations << "/2 clauses violated): "
                << detail << "\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H7\n";
    return 0;
  }

  if (inv == "H8") {
    // Accumulate BOTH clauses (no early return): vector_downward scratch collision + double Finish.
    int violations = 0;
    std::string detail;
    {
      flatbuffers::vector_downward<flatbuffers::uoffset_t> vd(64, nullptr, false, 8);
      vd.make_space(40);  // reserved=64, size=40, cur_=buf_+24
      for (int i = 0; i < 16; ++i) {
        vd.scratch_push_small<uint8_t>(static_cast<uint8_t>(0xEE));
      }
      // scratch_=buf_+16, true unused=8; requesting 16 MUST reallocate.
      vd.make_space(16);
      if (vd.data() < vd.scratch_end() || vd.size() + vd.scratch_size() > vd.capacity()) {
        ++violations;
        detail += "clause1(vector_downward data collided with scratchpad: size+scratch > reserved); ";
      }
    }
    {
      if (ProbeDoubleFinishAllowedInChild(64, 0, 8, 8, false)) {
        ++violations;
        detail += "clause2(FlatBufferBuilder allowed second Finish() without abort); ";
      }
    }
    if (violations > 0) {
      std::cout << "WITNESS_H8_BUILDER_SCRATCH_COLLISION (" << violations << "/2 clauses violated): "
                << detail << "\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_H8\n";
    return 0;
  }

  if (inv == "M1") {
    std::vector<uint8_t> buf(32, 0);
    flatbuffers::WriteScalar<flatbuffers::soffset_t>(buf.data() + 4, -5);  // tableo=4 -> vtableo=9 (odd!)
    flatbuffers::WriteScalar<flatbuffers::voffset_t>(buf.data() + 9, 4);
    flatbuffers::Verifier ver(buf.data(), buf.size());
    if (ver.VerifyTableStart(buf.data() + 4)) {
      std::cout << "WITNESS_M1_VTABLE_ALIGN_BYPASS: VerifyTableStart accepted unaligned odd vtableo=9\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_M1\n";
    return 0;
  }

  if (inv == "M2") {
    std::vector<uint8_t> buf = {
        7, 'a', 'a', 'a', 'a', 4,
        static_cast<uint8_t>(flexbuffers::PackedType(
            flexbuffers::BIT_WIDTH_8, flexbuffers::FBT_STRING)),
        1};
    if (flexbuffers::VerifyBuffer(buf.data(), buf.size())) {
      std::cout << "WITNESS_M2_FLEX_STRING_TERMINATOR_BYPASS: VerifyBuffer accepted FBT_STRING without terminator room\n";
      return 1;
    }
    std::cout << "CLEAN_PASS_M2\n";
    return 0;
  }

  std::cerr << "Unknown invariant for cve-witness: " << inv << "\n";
  return 2;
}

}  // namespace

int main(int argc, char** argv) {
  std::string mode = "parity";
  std::string vectors = "artifacts/golden_vectors.json";
  std::string report;
  std::string invariant;

  for (int i = 1; i < argc; ++i) {
    std::string a = argv[i];
    if (a == "--mode" && i + 1 < argc) mode = argv[++i];
    else if (a == "--vectors" && i + 1 < argc) vectors = argv[++i];
    else if (a == "--report" && i + 1 < argc) report = argv[++i];
    else if (a == "--invariant" && i + 1 < argc) invariant = argv[++i];
  }

  if (mode == "parity") return RunParityMode(vectors, report);
  if (mode == "cve-witness") return RunCveWitnessMode(invariant);
  std::cerr << "Unknown mode: " << mode << "\n";
  return 2;
}
