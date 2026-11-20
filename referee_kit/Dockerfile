FROM ubuntu:24.04

ENV DEBIAN_FRONTEND=noninteractive
RUN apt-get update && apt-get install -y --no-install-recommends \
    ca-certificates \
    clang \
    curl \
    git \
    lz4 \
    make \
    python3 \
    tar \
    xz-utils \
    zsh \
    && rm -rf /var/lib/apt/lists/*

# Install elan pinned to the repository's lean-toolchain (leanprover/lean4:v4.35.0-rc3)
RUN curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf \
    | sh -s -- -y --default-toolchain leanprover/lean4:v4.35.0-rc3
ENV PATH="/root/.elan/bin:${PATH}"

WORKDIR /workspace
COPY . /workspace

# Fetch prebuilt upstream Mathlib4 oleans matching lake-manifest.json (300d0e5357)
RUN lake exe cache get

# Track A: Zero-dependency Python 3 audit of all mathematical & certificate pillars
RUN python3 referee_kit/verify_standalone.py

CMD ["zsh", "referee_kit/run_kernel_audit.sh"]
